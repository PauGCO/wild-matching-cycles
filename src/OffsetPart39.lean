import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_810 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (r1_9 : G.red 1 9) (b4_11 : G.blue 4 11) (r0_9 : G.red 0 9) (r1_8 : G.red 1 8) (b0_11 : G.blue 0 11) (r5_8 : G.red 5 8) (r6_9 : G.red 6 9) (b1_10 : G.blue 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · rcases e39 G with r4_9|b4_9
    · rcases e33 G with r3_9|b3_9
      · rcases e42 G with r5_6|b5_6
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 633058920225 0 1 8 5 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 95189364410145 0 1 8 5 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 95191377641505 0 1 8 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
              · rcases e32 G with r3_8|b3_8
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 106184484341025 0 1 8 3 2 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 631468737825 0 1 8 3 2 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_0 G r0_9))
                    · rcases e29 G with r3_5|b3_5
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 496477028385 0 1 8 3 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                        · rcases e45 G with r5_9|b5_9
                          · rcases e25 G with r2_9|b2_9
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 151058302125345 0 1 8 3 2 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 111682042478625 0 1 8 3 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 633379767585 0 1 8 3 2 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_5 r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 645374441505 0 1 6 7 5 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 185819668444705 0 1 6 4 5 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 179222384035105 0 1 10 3 2 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_0 G b0_11))
                            · rcases e2 G with r0_4|b0_4
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 580698857505 0 1 7 6 5 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                · exact Or.inr (fast10 113903405435425 0 1 7 6 4 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                              · exact Or.inr (fast10 3661611300385 0 1 10 8 9 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                          · exact Or.inr (fast10 3661869025825 0 1 10 8 9 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                      · exact Or.inr (fast10 179221561964065 0 1 10 7 6 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                · rcases e15 G with r1_7|b1_7
                  · rcases e45 G with r5_9|b5_9
                    · rcases e3 G with r0_5|b0_5
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 481918739745 0 1 7 6 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 111670029975585 0 1 7 6 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                          · rcases e21 G with r2_5|b2_5
                            · rcases e59 G with r9_11|b9_11
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 151115007393825 0 1 7 6 5 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 113869050642465 0 1 7 6 5 11 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_0 G r0_9))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 149053423091745 0 1 7 6 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                    · rcases e30 G with r3_6|b3_6
                                      · exact Or.inl (fast9 619355592225 0 1 7 6 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 589288207905 0 1 7 6 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 73712208812065 0 1 10 11 4 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 179874639672865 0 1 10 6 7 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 179221813618465 0 1 10 6 7 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 3317739116065 0 1 10 8 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 179727210468385 0 1 10 2 3 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 113284930181665 0 1 7 6 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 73669550643745 0 1 10 11 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · rcases e5 G with r0_7|b0_7
        · rcases e21 G with r2_5|b2_5
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 208714102305 0 1 9 4 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 95191377641505 0 1 8 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
              · rcases e38 G with r4_8|b4_8
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 113265138204705 0 1 8 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 509360800545 0 1 2 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e48 G with r6_8|b6_8
                        · rcases e46 G with r5_10|b5_10
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 93013542961185 0 1 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 183990359180065 0 1 2 3 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 183620145333025 0 1 2 3 6 7 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 186189097222945 0 1 2 3 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186161203462945 0 1 2 3 9 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 3879513528865 0 1 10 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 179581181585185 0 1 10 8 9 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 130041560707585 0 2 3 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 3661577493025 0 1 10 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 73669549660705 0 1 10 11 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))

theorem b910_811 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (_r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (_r1_9 : G.red 1 9) (b4_11 : G.blue 4 11) (r0_9 : G.red 0 9) (r1_8 : G.red 1 8) (b0_11 : G.blue 0 11) (r5_8 : G.red 5 8) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e21 G with r2_5|b2_5
  · rcases e19 G with r1_11|b1_11
    · rcases e2 G with r0_4|b0_4
      · rcases e29 G with r3_5|b3_5
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 57827447039265 0 1 11 10 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e15 G with r1_7|b1_7
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 653714806305 0 1 7 6 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 653714810145 0 1 7 6 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e43 G with r5_7|b5_7
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 57827447035425 0 1 11 10 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 654568342305 0 1 2 3 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 57794782298145 0 1 11 10 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 53357794885665 0 1 11 6 7 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                              · rcases e45 G with r5_9|b5_9
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 53356385617185 0 1 11 3 2 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 483340469025 0 1 2 3 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 517012538145 0 1 2 3 5 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                        · rcases e46 G with r5_10|b5_10
                                          · rcases e33 G with r3_9|b3_9
                                            · exact Or.inl (fast9 57724366321185 0 1 11 10 5 2 3 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_0 G r0_4))
                                            · rcases e14 G with r1_6|b1_6
                                              · exact Or.inl (fast9 620743509345 0 4 5 3 2 1 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_1 G r1_2) r1_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                              · exact Or.inr (fast10 186251307415585 0 1 6 4 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 186186908250625 0 2 3 6 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                    · rcases e42 G with r5_6|b5_6
                                      · rcases e14 G with r1_6|b1_6
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 579875726625 0 1 6 5 2 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                          · rcases e46 G with r5_10|b5_10
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 580985094945 0 1 2 7 6 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                              · rcases e11 G with r1_3|b1_3
                                                · rcases e24 G with r2_8|b2_8
                                                  · exact Or.inl (fast9 579875722785 0 1 6 5 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                  · rcases e52 G with r7_8|b7_8
                                                    · exact Or.inl (fast9 654820000545 0 1 2 3 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                                    · rcases e12 G with r1_4|b1_4
                                                      · rcases e3 G with r0_5|b0_5
                                                        · rcases e57 G with r8_11|b8_11
                                                          · exact Or.inl (fast9 130395212366625 0 1 2 3 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                                          · rcases e18 G with r1_10|b1_10
                                                            · rcases e27 G with r2_11|b2_11
                                                              · exact Or.inl (fast9 76446129783585 0 1 2 11 10 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                              · rcases e55 G with r7_11|b7_11
                                                                · exact Or.inl (fast9 95177607217185 0 1 6 7 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                                                                · rcases e47 G with r5_11|b5_11
                                                                  · rcases e54 G with r7_10|b7_10
                                                                    · exact Or.inl (fast9 6078509678625 0 1 6 7 10 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                                    · rcases e40 G with r4_10|b4_10
                                                                      · exact Or.inl (fast9 113868178735905 0 1 2 3 5 11 10 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_0 G r0_9))
                                                                      · exact Or.inr (fast10 186179970937345 0 2 3 8 9 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                                                                  · exact Or.inr (fast10 176284375724545 0 2 3 8 9 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                                                            · exact Or.inr (fast10 179810785580065 0 1 10 2 3 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                                        · exact Or.inr (fast10 148461259928065 0 2 3 6 7 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                      · exact Or.inr (fast10 185853234345505 0 1 4 6 7 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 186334555681825 0 1 3 2 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 186178351870465 0 2 3 8 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 186334522135585 0 1 6 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 169622057263360 2 3 7 9 8 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
                                · exact Or.inr (fast10 186332934910465 0 2 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186334019203585 0 2 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186334304027425 0 1 2 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 113903510298880 2 3 7 5 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 106205954593905 0 4 5 2 3 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_1 G r1_11) r1_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 183988681480225 0 1 7 6 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 186332966367745 0 2 3 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 167569307349505 0 2 3 7 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
    · exact Or.inr (fast10 57610661304865 0 1 11 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 148804320436480 2 3 7 6 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))

theorem b910_812 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (b1_9 : G.blue 1 9) (r5_11 : G.red 5 11) (r6_11 : G.red 6 11) (r4_10 : G.red 4 10) (r5_8 : G.red 5 8) (r2_11 : G.red 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e1 G with r0_3|b0_3
  · rcases e49 G with r6_9|b6_9
    · exact Or.inl (fast9 123506183411745 0 1 5 8 9 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
    · rcases e19 G with r1_11|b1_11
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 123163928205345 0 1 5 8 7 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
        · rcases e29 G with r3_5|b3_5
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 53220357476385 0 1 11 6 7 9 8 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_0 G r0_3))
            · rcases e3 G with r0_5|b0_5
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 113250865259265 0 3 2 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 57616995029025 0 1 11 10 4 9 8 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_0 G r0_3))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 123146748598305 0 1 5 4 7 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 3805346568225 0 1 10 4 5 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 92938803843105 0 1 4 10 11 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 92359087064865 0 1 4 10 11 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_0 G r0_5))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 126443943401505 0 1 10 4 5 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_6 r6_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 129755261540385 0 1 8 5 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 563805133345 0 1 8 7 6 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · rcases e35 G with r3_11|b3_11
                            · rcases e55 G with r7_11|b7_11
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 144038008492065 0 1 10 4 5 6 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                · exact Or.inr (fast10 444617431585 0 1 4 5 6 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 113903942175265 0 1 4 6 7 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                            · exact Or.inr (fast10 148461249075745 0 1 4 6 7 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 3661577493025 0 1 10 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · rcases e34 G with r3_10|b3_10
                · rcases e41 G with r4_11|b4_11
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 132302175770145 0 1 5 8 9 2 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                    · rcases e55 G with r7_11|b7_11
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 111050795292705 0 1 5 4 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 224825796385 0 1 9 8 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 111276037046305 0 1 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 148667418345505 0 1 9 6 7 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 5722920804385 0 1 9 8 10 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 224790026785 0 1 9 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 57610661304865 0 1 11 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · rcases e54 G with r7_10|b7_10
    · rcases e41 G with r4_11|b4_11
      · rcases e33 G with r3_9|b3_9
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 165152100983040 2 3 9 8 5 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_2 G r2_11))
          · exact Or.inr (fast10 5723453366305 0 1 9 8 10 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
        · rcases e9 G with r0_11|b0_11
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 167488527532065 0 1 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e21 G with r2_5|b2_5
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 167127750300705 0 1 5 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 78067030041360 1 3 2 11 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 164941646864640 2 3 8 5 4 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_2 G r2_11))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 164941646856225 0 1 8 5 4 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e19 G with r1_11|b1_11
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 88551323599905 0 1 5 2 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 148796611756065 0 1 5 8 9 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                · rcases e55 G with r7_11|b7_11
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 111671418028065 0 1 5 4 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_0 G r0_9))
                                    · rcases e35 G with r3_11|b3_11
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 158765482509345 0 1 5 2 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 158700173002785 0 1 6 7 9 8 5 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) r2_11 (r11_0 G r0_11))
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 53220358037760 2 3 11 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                                            · rcases e43 G with r5_7|b5_7
                                              · rcases e3 G with r0_5|b0_5
                                                · rcases e22 G with r2_6|b2_6
                                                  · exact Or.inl (fast9 163828964001825 0 1 5 4 10 7 6 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_11 (r11_0 G r0_11))
                                                  · rcases e45 G with r5_9|b5_9
                                                    · rcases e10 G with r1_2|b1_2
                                                      · exact Or.inl (fast9 88512675201825 0 1 2 3 11 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                                      · rcases e34 G with r3_10|b3_10
                                                        · exact Or.inl (fast9 164928760599585 0 1 5 2 3 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                                                        · rcases e57 G with r8_11|b8_11
                                                          · exact Or.inl (fast9 164344242634785 0 1 5 4 10 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) r7_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                          · exact Or.inr (fast10 149161328534305 0 1 2 6 7 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                    · exact Or.inr (fast10 662591452705 0 1 3 7 6 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                                · exact Or.inr (fast10 443550349345 0 1 3 7 6 9 8 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) b2_4 (b4_5 G) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 663444861985 0 1 3 2 4 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 158765483753505 0 1 4 5 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 132668654313505 0 1 4 6 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 92923345541665 0 1 8 10 11 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 57610661304865 0 1 11 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 4413202012705 0 1 8 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · rcases e35 G with r3_11|b3_11
                      · rcases e19 G with r1_11|b1_11
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 165079085809665 0 9 8 5 4 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 113251999306785 0 1 5 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 163828964001825 0 1 5 4 10 7 6 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_11 (r11_0 G r0_11))
                                · rcases e55 G with r7_11|b7_11
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 60027879563520 2 3 11 6 7 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_2 G r2_9))
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 161656249516065 0 1 10 4 5 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 108852818245665 0 1 10 7 6 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 164928760599585 0 1 5 2 3 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                                            · exact Or.inr (fast10 4833862561825 0 1 3 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e45 G with r5_9|b5_9
                                          · rcases e48 G with r6_8|b6_8
                                            · exact Or.inl (fast9 163863323738145 0 1 5 4 10 7 6 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_8 r8_11 (r11_0 G r0_11))
                                            · rcases e20 G with r2_4|b2_4
                                              · rcases e29 G with r3_5|b3_5
                                                · rcases e14 G with r1_6|b1_6
                                                  · exact Or.inl (fast9 163828357039905 0 1 6 7 10 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                  · rcases e6 G with r0_8|b0_8
                                                    · exact Or.inl (fast9 148472728012065 0 1 5 3 2 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                    · rcases e59 G with r9_11|b9_11
                                                      · rcases e32 G with r3_8|b3_8
                                                        · exact Or.inl (fast9 158909498418465 0 1 5 4 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                        · rcases e16 G with r1_8|b1_8
                                                          · exact Or.inl (fast9 167138656998945 0 1 8 5 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_0 G r0_11))
                                                          · rcases e43 G with r5_7|b5_7
                                                            · rcases e3 G with r0_5|b0_5
                                                              · rcases e10 G with r1_2|b1_2
                                                                · exact Or.inl (fast9 166028408931105 0 1 2 3 5 4 10 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_7 G r7_10) r7_11 (r11_0 G r0_11))
                                                                · rcases e42 G with r5_6|b5_6
                                                                  · rcases e24 G with r2_8|b2_8
                                                                    · exact Or.inl (fast9 167422123771425 0 1 5 9 8 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_4 r4_10 (r10_11 G) (r11_0 G r0_11))
                                                                    · rcases e52 G with r7_8|b7_8
                                                                      · exact Or.inl (fast9 164408667144225 0 1 5 4 10 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                      · rcases e2 G with r0_4|b0_4
                                                                        · exact Or.inl (fast9 129743785101345 0 1 5 6 7 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
                                                                        · exact Or.inr (fast10 3661611300385 0 1 10 8 9 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                                                  · rcases e2 G with r0_4|b0_4
                                                                    · exact Or.inl (fast9 105554277660705 0 1 5 7 6 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
                                                                    · exact Or.inr (fast10 443868136225 0 1 2 3 7 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                                              · exact Or.inr (fast10 427226121505 0 1 8 3 2 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                                            · exact Or.inr (fast10 663664079905 0 1 3 2 6 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                                                      · exact Or.inr (fast10 151158773527585 0 1 3 2 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                                · exact Or.inr (fast10 3659488917025 0 1 10 8 9 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                                              · exact Or.inr (fast10 3661040757025 0 1 10 8 9 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 3659453147425 0 1 10 8 9 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 74103654483745 0 1 10 11 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 132668939318305 0 1 3 2 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 9523107868705 0 1 3 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 57610661304865 0 1 11 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 163828964001825 0 1 5 4 10 7 6 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 76375406950945 0 1 3 11 10 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 164941646856225 0 1 8 5 4 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                · exact Or.inr (fast10 289500846625 0 1 8 9 3 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
          · rcases e39 G with r4_9|b4_9
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 113539761373200 1 5 8 9 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
              · exact Or.inr (fast10 186334018810465 0 2 3 7 6 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186334019203585 0 2 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 111276563341345 0 1 9 8 10 11 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
    · rcases e28 G with r3_4|b3_4
      · rcases e21 G with r2_5|b2_5
        · rcases e45 G with r5_9|b5_9
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 158701059252480 2 3 4 5 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_2 G r2_11))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 158765483761920 2 3 4 5 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_2 G r2_11))
              · rcases e19 G with r1_11|b1_11
                · rcases e3 G with r0_5|b0_5
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 53429400917025 0 1 11 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 52777977411105 0 1 11 6 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 53364976407585 0 1 11 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e46 G with r5_10|b5_10
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 123147858953505 0 1 4 3 2 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 87961812629025 0 1 7 6 11 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 92938806953505 0 1 4 10 11 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e20 G with r2_4|b2_4
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 92908742211105 0 1 4 10 11 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                          · rcases e32 G with r3_8|b3_8
                                            · exact Or.inl (fast9 92393346135585 0 1 4 10 11 2 3 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_0 G r0_5))
                                            · rcases e59 G with r9_11|b9_11
                                              · exact Or.inl (fast9 106068521993505 0 1 4 3 2 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                              · rcases e14 G with r1_6|b1_6
                                                · exact Or.inl (fast9 75866362513185 0 1 6 11 10 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                · exact Or.inr (fast10 167844151059745 0 1 6 7 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 5722625059105 0 1 9 8 10 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 726728538145 0 1 7 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 5723453327905 0 1 9 8 10 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 53291963930145 0 1 11 4 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                · exact Or.inr (fast10 7178299877665 0 1 4 6 7 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 9523352008225 0 1 4 6 7 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 111276563302945 0 1 9 8 10 11 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 53429400917025 0 1 11 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 53364976407585 0 1 11 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 111566080193040 1 2 3 4 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5))
                            · exact Or.inr (fast10 76100254892065 0 1 9 11 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 371391537985 0 3 2 1 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 5722920804385 0 1 9 8 10 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · rcases e39 G with r4_9|b4_9
                  · rcases e22 G with r2_6|b2_6
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 148795001544960 2 3 5 8 9 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
                      · exact Or.inr (fast10 224790026785 0 1 9 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57610409650465 0 1 11 10 8 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 57610946977825 0 1 11 10 8 9 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
          · rcases e9 G with r0_11|b0_11
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 167138657002785 0 1 8 5 2 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 290033408545 0 1 8 9 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 186333740212225 0 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 5722634455585 0 1 9 8 10 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
      · exact Or.inr (fast10 5722625055265 0 1 9 8 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_813 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (b3_7 : G.blue 3 7) (b1_9 : G.blue 1 9) (r5_11 : G.red 5 11) (r6_11 : G.red 6 11) (r4_10 : G.red 4 10) (r5_8 : G.red 5 8) (b2_11 : G.blue 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e12 G with r1_4|b1_4
    · rcases e45 G with r5_9|b5_9
      · rcases e53 G with r7_9|b7_9
        · exact Or.inl (fast9 92842318037025 0 1 4 10 11 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
        · rcases e29 G with r3_5|b3_5
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 92391346470945 0 1 4 10 11 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 73668983162640 1 4 10 11 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_1 G r1_5))
              · rcases e46 G with r5_10|b5_10
                · rcases e1 G with r0_3|b0_3
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 4840433621025 0 1 4 10 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 4904858130465 0 1 4 10 5 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 111050796275745 0 1 4 5 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                          · rcases e35 G with r3_11|b3_11
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 141106977411105 0 1 4 5 9 8 6 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_3 G r3_11) (r3_0 G r0_3))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 141171401920545 0 1 4 5 8 9 6 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 92361282773025 0 1 4 10 11 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 225577441825 0 1 9 8 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 111276311214625 0 1 9 8 10 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                        · exact Or.inr (fast10 111276563302945 0 1 9 8 10 11 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 92359134246945 0 1 4 10 11 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
                    · exact Or.inr (fast10 111276562884385 0 1 9 8 10 11 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                · exact Or.inr (fast10 167333091215905 0 1 9 7 6 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
      · exact Or.inr (fast10 186333740212480 2 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
    · exact Or.inr (fast10 132668369032720 1 4 6 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
  · exact Or.inr (fast10 111276596430625 0 1 9 8 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_814 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r2_10 : G.red 2 10) (r6_9 : G.red 6 9) (r3_8 : G.red 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · rcases e9 G with r0_11|b0_11
    · rcases e15 G with r1_7|b1_7
      · exact Or.inl (fast9 167470237247265 0 1 7 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e16 G with r1_8|b1_8
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 148724248499745 0 1 8 9 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 158757141103905 0 1 8 3 2 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
            · rcases e47 G with r5_11|b5_11
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 166314027013665 0 1 8 9 3 2 10 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_5 G r5_10) r5_11 (r11_0 G r0_11))
                · exact Or.inr (fast10 8350295460385 0 1 7 6 4 5 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · exact Or.inr (fast10 111276855919105 0 2 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e29 G with r3_5|b3_5
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 158744260595745 0 1 4 5 3 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
            · rcases e47 G with r5_11|b5_11
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 150840668463360 2 3 9 6 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 115656296505600 2 3 9 6 7 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10))
                  · rcases e31 G with r3_7|b3_7
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 150978673516800 2 3 5 4 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 167422170523425 0 1 6 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 106186495238400 2 3 8 4 5 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_2 G r2_9))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 158744259478785 0 4 5 3 2 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 123434768605440 2 3 8 9 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e17 G with r1_9|b1_9
                                      · exact Or.inl (fast9 167333335164705 0 1 9 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 167488527540480 2 3 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
                                          · rcases e28 G with r3_4|b3_4
                                            · exact Or.inl (fast9 95178492944640 2 3 4 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_2 G r2_9))
                                            · rcases e51 G with r6_11|b6_11
                                              · rcases e6 G with r0_8|b0_8
                                                · exact Or.inl (fast9 167479934465025 0 8 3 2 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e43 G with r5_7|b5_7
                                                  · exact Or.inl (fast9 150922557661440 2 3 8 9 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_2 G r2_10))
                                                  · exact Or.inr (fast10 507936021025 0 1 6 7 5 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 75892130355745 0 1 6 11 10 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 167569273457185 0 1 6 7 4 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 150771663786240 2 9 6 7 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                                      · exact Or.inr (fast10 6005488917025 0 1 6 7 10 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 9239599094305 0 1 6 7 4 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 133330372665600 2 3 8 9 6 7 11 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) r5_10 (r10_2 G r2_10))
                            · exact Or.inr (fast10 8350547118625 0 1 6 7 4 5 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e48 G with r6_8|b6_8
                        · rcases e25 G with r2_9|b2_9
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 158744259478785 0 4 5 3 2 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 88580535908385 0 1 6 7 11 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 150931428614400 2 3 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                                · exact Or.inr (fast10 290033408545 0 1 8 9 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 115600454088705 0 9 8 6 7 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 11584936306465 0 1 4 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 5525596314145 0 1 5 4 10 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 727014847105 0 2 3 7 6 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e7 G with r0_9|b0_9
                · rcases e23 G with r2_7|b2_7
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 130361971475745 0 1 6 7 2 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_0 G r0_9))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 167277785794305 0 9 8 3 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 92372002642465 0 1 8 10 11 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 92374418524705 0 1 8 10 11 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                · exact Or.inr (fast10 132668123840545 0 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e7 G with r0_9|b0_9
            · rcases e54 G with r7_10|b7_10
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 165079081305345 0 9 8 3 2 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                · exact Or.inr (fast10 92371971185185 0 1 8 10 11 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 4412383140385 0 1 8 10 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 727833719425 0 2 3 5 4 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e53 G with r7_9|b7_9
      · rcases e39 G with r4_9|b4_9
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 63085646127360 2 3 11 7 6 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_2 G r2_10))
          · rcases e31 G with r3_7|b3_7
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 150909667733760 2 5 4 9 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10))
              · rcases e52 G with r7_8|b7_8
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 150977570545920 2 3 7 6 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 150841236660480 2 3 9 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                    · rcases e17 G with r1_9|b1_9
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 10128942200865 0 1 9 6 7 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 70876365606945 0 1 7 11 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 76417014461985 0 1 7 11 10 2 3 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_0 G r0_6))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 76455518172705 0 1 7 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 76416864056865 0 1 7 11 10 2 3 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_0 G r0_4))
                                    · rcases e11 G with r1_3|b1_3
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 92842563609360 1 3 2 10 11 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                                        · rcases e25 G with r2_9|b2_9
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 111671162975265 0 1 3 2 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                                            · rcases e1 G with r0_3|b0_3
                                              · exact Or.inl (fast9 148778539587105 0 1 7 6 9 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                              · rcases e23 G with r2_7|b2_7
                                                · rcases e22 G with r2_6|b2_6
                                                  · exact Or.inl (fast9 57829419394320 1 3 11 10 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                                                  · exact Or.inr (fast10 132667318543105 0 3 2 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 92361245239585 0 1 5 10 11 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                          · rcases e14 G with r1_6|b1_6
                                            · exact Or.inl (fast9 92940558934800 1 3 2 10 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6))
                                            · exact Or.inr (fast10 186332917007905 0 1 6 4 5 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 57828094010640 1 7 11 10 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                                        · exact Or.inr (fast10 185851947922465 0 1 3 2 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 76519942682145 0 1 7 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 132667318546945 0 2 3 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 11583614117665 0 1 5 4 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e24 G with r2_8|b2_8
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 233347510305 0 1 9 6 7 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_3 G r3_8) r3_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 129950829004065 0 1 9 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 572959306785 0 1 3 2 8 7 6 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_0 G r0_4))
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 95211959101200 1 3 6 7 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_1 G r1_9))
                                        · rcases e45 G with r5_9|b5_9
                                          · exact Or.inl (fast9 150978674499840 2 3 4 5 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                                          · exact Or.inr (fast10 11584406574625 0 1 7 6 3 2 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 185818916794945 0 2 3 1 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 185852703868705 0 1 7 6 4 5 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 185818346252065 0 1 7 6 4 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e28 G with r3_4|b3_4
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 3782121772065 0 1 10 2 3 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_4 r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 148711365891585 0 5 4 9 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 10331665670400 2 3 4 5 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_2 G r2_10))
                                  · rcases e15 G with r1_7|b1_7
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 57726776861985 0 1 11 10 2 3 4 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 r4_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 150994709541120 2 6 7 8 9 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10))
                                        · exact Or.inr (fast10 111274171566625 0 1 9 8 10 11 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 186334272749665 0 5 4 6 7 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 5722634455585 0 1 9 8 10 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                          · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 111276855918625 0 1 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e17 G with r1_9|b1_9
                  · rcases e30 G with r3_6|b3_6
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 115656288663585 0 1 9 6 7 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 74321556959760 1 2 10 11 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_1 G r1_9))
                        · exact Or.inr (fast10 185853809066785 0 1 2 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185853807711265 0 1 5 2 3 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186042255081505 0 1 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 151060178346240 2 3 8 5 4 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_2 G r2_10))
              · exact Or.inr (fast10 185852990206465 0 2 3 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e43 G with r5_7|b5_7
          · rcases e11 G with r1_3|b1_3
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 111052562445345 0 1 3 2 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 10185069830400 2 3 8 9 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_2 G r2_10))
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 151046570799360 2 4 5 7 6 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_2 G r2_10))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 151068767166720 2 3 5 4 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_2 G r2_10))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 111639202378785 0 1 3 2 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150995849981985 0 1 3 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 151068079038720 2 3 5 7 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_2 G r2_10))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 150922825048320 2 3 8 9 6 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                                · exact Or.inr (fast10 186325684191265 0 1 5 6 7 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 148797262935585 0 1 3 8 9 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                            · exact Or.inr (fast10 113902619986465 0 1 5 4 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                          · exact Or.inr (fast10 148806275694625 0 1 5 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 186332864726305 0 1 5 3 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186332866818625 0 2 3 1 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186334022336545 0 1 5 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186334559076385 0 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e39 G with r4_9|b4_9
    · rcases e48 G with r6_8|b6_8
      · rcases e54 G with r7_10|b7_10
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 150989650141440 2 3 8 6 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) r6_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
          · rcases e17 G with r1_9|b1_9
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167355380416545 0 1 9 3 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 6843896186145 0 1 9 3 2 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                · rcases e31 G with r3_7|b3_7
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 150931327115520 2 5 4 9 8 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 148659823990305 0 1 9 8 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · exact Or.inr (fast10 150676635416065 0 7 6 4 5 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact Or.inr (fast10 150677740613665 0 1 5 4 6 7 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
            · rcases e5 G with r0_7|b0_7
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 148659824121345 0 4 9 8 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · exact Or.inr (fast10 76373118562945 0 2 3 11 10 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 111276855918625 0 1 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 148435767695905 0 1 5 4 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 148459926886945 0 1 5 4 6 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 148803440384545 0 1 5 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))

theorem b910_815 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r2_10 : G.red 2 10) (r6_9 : G.red 6 9) (b3_8 : G.blue 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e54 G with r7_10|b7_10
    · rcases e51 G with r6_11|b6_11
      · rcases e53 G with r7_9|b7_9
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 166316166108705 0 1 8 9 3 2 10 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) r7_11 (r11_0 G r0_11))
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 165143505814785 0 8 9 3 2 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
            · rcases e31 G with r3_7|b3_7
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 165134915880225 0 1 9 3 2 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                · rcases e47 G with r5_11|b5_11
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 150930258796800 2 3 7 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 151003339956480 2 3 7 6 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_2 G r2_10))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 94560420333345 0 1 4 5 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 150977570545920 2 3 7 6 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 167470237247265 0 1 7 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e29 G with r3_5|b3_5
                                · rcases e41 G with r4_11|b4_11
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 158626622764545 0 7 6 9 8 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 r5_11 (r11_0 G r0_11))
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 162728316003585 0 7 6 10 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                                      · rcases e35 G with r3_11|b3_11
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 115656297488640 2 3 9 6 7 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_2 G r2_10))
                                          · exact Or.inr (fast10 7731820206625 0 1 7 6 4 5 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 129785409079585 0 1 5 4 6 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_0 G b0_8))
                                  · exact Or.inr (fast10 113284930181665 0 1 7 6 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 443262802465 0 1 7 6 4 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 363620479585 0 2 3 8 9 1 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 167470237247265 0 1 7 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e5 G with r0_7|b0_7
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 164928759743745 0 5 4 3 2 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 362801607265 0 2 3 8 9 1 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 111276855918625 0 1 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · rcases e47 G with r5_11|b5_11
                · rcases e41 G with r4_11|b4_11
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 115656297488640 2 3 9 6 7 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_2 G r2_10))
                    · exact Or.inr (fast10 4413202012705 0 1 8 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 92374126991905 0 1 8 10 11 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 150677208052225 0 2 3 7 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 113284144732705 0 1 5 4 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 7732639078945 0 1 5 4 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · rcases e53 G with r7_9|b7_9
    · rcases e39 G with r4_9|b4_9
      · rcases e51 G with r6_11|b6_11
        · rcases e31 G with r3_7|b3_7
          · rcases e22 G with r2_6|b2_6
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 148709910585600 2 3 7 9 4 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
              · rcases e15 G with r1_7|b1_7
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 70958043919905 0 1 7 11 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 150977570545920 2 3 7 6 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 481952285985 0 1 7 3 2 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 57692450219280 1 6 11 10 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
                          · exact Or.inr (fast10 113284113275425 0 1 6 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 185836096664065 0 2 3 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 7731820206625 0 1 7 6 4 5 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 185851912156705 0 1 5 4 6 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 185853522767905 0 1 5 4 6 7 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 113284144732705 0 1 5 4 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · rcases e43 G with r5_7|b5_7
        · rcases e18 G with r1_10|b1_10
          · rcases e22 G with r2_6|b2_6
            · rcases e31 G with r3_7|b3_7
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 3888673477665 0 1 10 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e35 G with r3_11|b3_11
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 3712739791905 0 1 10 2 3 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 150858316980480 2 3 9 8 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 150849821099280 1 8 9 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 151067811651840 2 3 7 5 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) r5_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_2 G r2_10))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 109472391386145 0 1 10 2 3 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e54 G with r7_10|b7_10
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 3713126126625 0 1 10 2 3 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 74219568256545 0 1 10 11 3 2 6 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 r6_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 150909672763920 1 2 3 9 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_1 G r1_10))
                                        · exact Or.inr (fast10 76375947477025 0 1 5 11 10 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 726442215265 0 7 6 4 5 1 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 7732639078945 0 1 5 4 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 113284144732705 0 1 5 4 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 148803440384545 0 1 5 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 185853522767905 0 1 5 4 6 7 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 185851912156705 0 1 5 4 6 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186178250093185 0 2 3 8 9 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 516557281825 0 1 5 7 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_816 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r2_10 : G.red 2 10) (b6_9 : G.blue 6 9) (r3_11 : G.red 3 11) (r4_7 : G.red 4 7) (r1_11 : G.red 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e44 G with r5_8|b5_8
  · exact Or.inl (fast9 150858315997440 2 3 9 8 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_2 G r2_10))
  · rcases e31 G with r3_7|b3_7
    · rcases e3 G with r0_5|b0_5
      · exact Or.inl (fast9 57176493679905 0 1 11 10 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
      · rcases e15 G with r1_7|b1_7
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 76455518172705 0 1 7 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e41 G with r4_11|b4_11
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 167487131903760 1 7 6 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 95177280882465 0 1 7 4 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                · rcases e47 G with r5_11|b5_11
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 76455249933840 1 7 4 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_4 G r4_7) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 115449531758625 0 1 7 4 5 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 129743186380065 0 1 7 3 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 158699587322640 1 7 2 3 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_1 G r1_11))
                              · rcases e29 G with r3_5|b3_5
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 94558956586785 0 1 7 4 11 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_6 (r6_0 G r0_6))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 167495721830160 1 7 6 3 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_1 G r1_11))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 150857781223680 2 3 9 8 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                                      · rcases e34 G with r3_10|b3_10
                                        · rcases e1 G with r0_3|b0_3
                                          · exact Or.inl (fast9 111051488597025 0 1 7 2 10 11 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                          · rcases e27 G with r2_11|b2_11
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 150771948990720 2 9 3 6 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_3 G r3_9) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                                              · exact Or.inr (fast10 581518534945 0 1 5 4 6 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 169356553357345 0 1 5 4 6 7 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_2 G b2_8) b2_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 11026878994465 0 1 5 4 6 7 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_0 G b0_10))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 167495721830160 1 7 6 3 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_1 G r1_11))
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 160530401018640 1 10 2 3 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_1 G r1_11))
                                      · exact Or.inr (fast10 3659421686305 0 1 10 8 9 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 167568236349985 0 1 5 4 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 113250508511265 0 1 7 4 5 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                              · exact Or.inr (fast10 727014843265 0 3 2 7 6 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e57 G with r8_11|b8_11
                            · rcases e40 G with r4_10|b4_10
                              · rcases e20 G with r2_4|b2_4
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 164927335925520 1 7 6 5 4 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_1 G r1_11))
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 115745886839040 2 3 7 9 8 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 164927558337825 0 1 7 3 2 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 186334559076385 0 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 11583647671585 0 1 5 4 2 3 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 6004501944865 0 1 5 4 10 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e53 G with r7_9|b7_9
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 167332470474000 1 7 9 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                                  · exact Or.inr (fast10 169359271290145 0 1 5 4 2 3 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 b6_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169841884659745 0 1 5 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 92865920277025 0 1 5 10 11 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 150676129998625 0 1 5 4 6 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e23 G with r2_7|b2_7
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 76455249933840 1 7 4 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_4 G r4_7) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 148434942776865 0 1 7 6 3 2 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 167469906093840 1 7 4 5 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 167487081768720 1 7 4 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_4 G r4_7) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 52779082597665 0 1 11 3 2 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_7 (r7_0 G r0_7))
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 52779113801505 0 1 11 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e54 G with r7_10|b7_10
                                          · rcases e18 G with r1_10|b1_10
                                            · rcases e21 G with r2_5|b2_5
                                              · exact Or.inl (fast9 144038445925665 0 1 10 3 2 5 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                              · rcases e46 G with r5_10|b5_10
                                                · exact Or.inl (fast9 108854071621665 0 1 10 5 4 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_0 G r0_7))
                                                · rcases e52 G with r7_8|b7_8
                                                  · exact Or.inl (fast9 57692416664865 0 1 11 10 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                                  · rcases e17 G with r1_9|b1_9
                                                    · exact Or.inl (fast9 129950946968865 0 1 9 3 2 10 11 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_0 G r0_7))
                                                    · exact Or.inr (fast10 233346406945 0 1 9 6 7 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 3659421686305 0 1 10 8 9 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 76593883512865 0 1 5 11 10 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_0 G b0_9))
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 150633686979600 1 7 6 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10))
                                        · exact Or.inr (fast10 74249940631585 0 1 10 11 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 95140660130305 0 2 3 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 132238553813025 0 1 7 9 8 4 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                    · rcases e54 G with r7_10|b7_10
                                      · rcases e45 G with r5_9|b5_9
                                        · exact Or.inl (fast9 132217084219425 0 1 7 9 5 4 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                        · rcases e18 G with r1_10|b1_10
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 131942273421345 0 1 7 6 5 4 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                            · rcases e21 G with r2_5|b2_5
                                              · exact Or.inl (fast9 131942206313505 0 1 7 2 5 4 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                              · rcases e24 G with r2_8|b2_8
                                                · exact Or.inl (fast9 148731227837985 0 1 7 9 8 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                                · rcases e43 G with r5_7|b5_7
                                                  · exact Or.inl (fast9 113250507528225 0 1 7 5 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                                  · rcases e11 G with r1_3|b1_3
                                                    · rcases e17 G with r1_9|b1_9
                                                      · exact Or.inl (fast9 113456930199585 0 1 9 7 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                                      · exact Or.inr (fast10 111274171566625 0 1 9 8 10 11 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 727583306785 0 1 3 2 5 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 74247256279585 0 1 10 11 5 4 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 76593883512865 0 1 5 11 10 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 76375410084385 0 1 5 11 10 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                · exact Or.inr (fast10 76373245864225 0 1 5 11 10 8 9 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 9238561987105 0 1 5 4 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 76375661742625 0 1 5 11 10 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                    · exact Or.inr (fast10 76373245860385 0 1 5 11 10 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · rcases e22 G with r2_6|b2_6
              · rcases e5 G with r0_7|b0_7
                · rcases e34 G with r3_10|b3_10
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 148724248499745 0 1 8 9 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 130361719817505 0 1 7 6 2 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_0 G r0_9))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 53148350103585 0 1 11 3 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 57177028453665 0 1 11 10 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e51 G with r6_11|b6_11
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 108853916685345 0 1 10 2 3 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 53294437262625 0 1 11 6 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 95277561413665 0 1 5 4 11 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 105840971848225 0 1 8 9 6 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 3659421686305 0 1 10 8 9 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 132668405973025 0 1 5 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 9238561987105 0 1 5 4 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 95140659331105 0 1 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 95137974979105 0 1 5 4 11 10 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_0 G b0_2))
        · rcases e29 G with r3_5|b3_5
          · rcases e41 G with r4_11|b4_11
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 53366049042465 0 1 11 7 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e27 G with r2_11|b2_11
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 150858126270720 2 3 9 8 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_2 G r2_10))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 52778863383585 0 1 11 2 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 53430473551905 0 1 11 7 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e59 G with r9_11|b9_11
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 167126611814160 1 6 7 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 53075334684705 0 1 11 9 8 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 150785301561600 2 9 8 3 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                                  · rcases e28 G with r3_4|b3_4
                                    · rcases e51 G with r6_11|b6_11
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 98145917149440 2 3 8 9 11 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_2 G r2_10))
                                        · exact Or.inr (fast10 8350295460385 0 1 7 6 4 5 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 113902619986465 0 1 5 4 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 518234854945 0 1 5 4 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 167843905994785 0 1 7 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e51 G with r6_11|b6_11
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 53396450598945 0 1 11 6 7 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 158546441682960 1 8 9 3 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_1 G r1_11))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 74257384546560 2 3 10 11 6 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_2 G r2_8))
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 52777976428065 0 1 11 6 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 362767069825 0 2 3 8 9 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7) b1_5 (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 727547414305 0 1 5 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 113284144732705 0 1 5 4 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 378837309985 0 1 7 6 9 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 9238561987105 0 1 5 4 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 167568236349985 0 1 5 4 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
            · exact Or.inr (fast10 148804320428065 0 1 7 6 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
          · rcases e38 G with r4_8|b4_8
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 150858159694080 2 3 9 8 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10))
              · exact Or.inr (fast10 94588945603105 0 1 7 6 11 10 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 370248489505 0 1 7 6 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · rcases e46 G with r5_10|b5_10
      · rcases e39 G with r4_9|b4_9
        · rcases e9 G with r0_11|b0_11
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 165141498070800 1 8 9 4 5 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_1 G r1_11))
            · rcases e51 G with r6_11|b6_11
              · rcases e27 G with r2_11|b2_11
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 167350455640320 2 3 9 8 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
                  · exact Or.inr (fast10 444616448545 0 1 5 4 6 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 167568236349985 0 1 5 4 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
              · exact Or.inr (fast10 111070122383905 0 1 5 8 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 185852990206465 0 2 3 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 363045755425 0 1 5 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 4834106317345 0 1 5 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))

theorem b910_817 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r2_10 : G.red 2 10) (b6_9 : G.blue 6 9) (r3_11 : G.red 3 11) (r4_7 : G.red 4 7) (b1_11 : G.blue 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e21 G with r2_5|b2_5
  · rcases e32 G with r3_8|b3_8
    · rcases e31 G with r3_7|b3_7
      · rcases e28 G with r3_4|b3_4
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 150656549863680 2 5 4 3 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 151068766060800 2 5 4 3 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_2 G r2_10))
            · rcases e3 G with r0_5|b0_5
              · rcases e30 G with r3_6|b3_6
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3300524577825 0 1 10 2 3 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167126927369985 0 5 4 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 186334559076385 0 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 57610409646625 0 1 11 10 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 57610420682785 0 1 11 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 57608514345505 0 1 11 10 8 9 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 57610661304865 0 1 11 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · rcases e5 G with r0_7|b0_7
      · rcases e40 G with r4_10|b4_10
        · rcases e54 G with r7_10|b7_10
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 290186614305 0 1 8 9 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_0 G r0_7))
            · rcases e47 G with r5_11|b5_11
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 7921624162560 2 3 9 8 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 150857781223680 2 3 9 8 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e31 G with r3_7|b3_7
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 8285534434305 0 7 3 2 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 9004674139425 0 1 9 3 2 5 4 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_0 G r0_7))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 148868676460800 2 3 7 4 8 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 92567124844800 2 3 9 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                              · exact Or.inr (fast10 113284144732705 0 1 5 4 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 444616448545 0 1 5 4 6 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57554541517345 0 1 11 10 9 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 53292059433505 0 1 11 5 4 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 7732639078945 0 1 5 4 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 57690101750305 0 1 11 10 4 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · rcases e2 G with r0_4|b0_4
        · rcases e46 G with r5_10|b5_10
          · rcases e23 G with r2_7|b2_7
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 129950678598945 0 1 9 3 2 10 11 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_0 G r0_4))
              · exact Or.inr (fast10 363620479585 0 2 3 8 9 1 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 445153315105 0 1 5 4 6 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 151067960766720 2 5 4 7 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_2 G r2_10))
            · exact Or.inr (fast10 57765822595105 0 1 11 10 5 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
        · exact Or.inr (fast10 95140659200065 0 4 5 1 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
  · exact Or.inr (fast10 57608523745825 0 1 11 10 8 9 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))

theorem b910_818 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r2_10 : G.red 2 10) (b6_9 : G.blue 6 9) (r3_11 : G.red 3 11) (b4_7 : G.blue 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e32 G with r3_8|b3_8
    · rcases e30 G with r3_6|b3_6
      · rcases e19 G with r1_11|b1_11
        · rcases e6 G with r0_8|b0_8
          · rcases e27 G with r2_11|b2_11
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 53366948385825 0 1 11 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e34 G with r3_10|b3_10
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 88550464845345 0 1 6 7 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 88549345162785 0 1 4 5 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 59412287162145 0 1 11 5 4 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_0 G r0_8))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 53366411523105 0 1 11 2 7 6 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 6006917827105 0 1 5 4 10 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 52777724765985 0 1 11 7 6 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 148804570450465 0 1 6 7 9 8 10 11 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_0 G b0_2))
                      · exact Or.inr (fast10 76375662395425 0 1 5 11 10 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                · exact Or.inr (fast10 9238561987105 0 1 5 4 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 167568236349985 0 1 5 4 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · rcases e47 G with r5_11|b5_11
            · rcases e17 G with r1_9|b1_9
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 129948539503905 0 1 9 3 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 158555000819745 0 1 9 8 3 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e27 G with r2_11|b2_11
                      · rcases e38 G with r4_8|b4_8
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 148657417508385 0 1 9 8 3 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 158553136791585 0 1 9 8 4 5 6 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_3 G r3_6) r3_11 (r11_0 G r0_11))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 167353408438305 0 1 9 3 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e31 G with r3_7|b3_7
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 129950829004065 0 1 9 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 167333620369185 0 1 9 3 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 93011818521360 1 3 2 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                                      · exact Or.inr (fast10 662909105185 0 1 3 2 7 4 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 4834106317345 0 1 5 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 167349189633825 0 1 9 8 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 129950829004065 0 1 9 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 158553018365985 0 1 9 8 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 167350447925025 0 1 9 8 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e25 G with r2_9|b2_9
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 140946070459425 0 1 9 2 3 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 140945635955745 0 1 9 2 3 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 158537569293345 0 1 9 2 3 7 6 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_0 G r0_11))
                                            · rcases e18 G with r1_10|b1_10
                                              · rcases e14 G with r1_6|b1_6
                                                · exact Or.inl (fast9 167559609468705 0 1 6 3 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e50 G with r6_10|b6_10
                                                  · exact Or.inl (fast9 167333653926945 0 1 9 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e59 G with r9_11|b9_11
                                                    · rcases e23 G with r2_7|b2_7
                                                      · exact Or.inl (fast9 167333368722465 0 1 9 2 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                      · rcases e58 G with r9_10|b9_10
                                                        · exact Or.inl (fast9 162933888214305 0 1 9 10 2 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                                                        · exact Or.inr (fast10 8132926638625 0 1 5 4 8 9 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 130333554245665 0 1 5 4 6 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                              · rcases e59 G with r9_11|b9_11
                                                · rcases e23 G with r2_7|b2_7
                                                  · exact Or.inl (fast9 167333368722465 0 1 9 2 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e1 G with r0_3|b0_3
                                                    · exact Or.inl (fast9 111256840737825 0 1 9 2 10 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                                    · exact Or.inr (fast10 444616452385 0 1 5 4 6 9 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                                · exact Or.inr (fast10 151158525263905 0 1 5 4 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 165135167538465 0 1 9 3 2 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 8350862674465 0 1 5 4 7 6 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                · exact Or.inr (fast10 443542968865 0 1 5 7 6 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 436060068385 0 1 5 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 167568236349985 0 1 5 4 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                    · exact Or.inr (fast10 9238561987105 0 1 5 4 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · rcases e46 G with r5_10|b5_10
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 76455558451200 3 6 7 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 76519982960640 3 6 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9))
                    · rcases e31 G with r3_7|b3_7
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 163829384443425 0 1 4 5 10 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 167140346840865 0 1 8 3 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 58926955525665 0 1 11 5 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e59 G with r9_11|b9_11
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 60474222269985 0 1 11 7 3 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 92773847036160 2 4 5 10 11 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_2 G r2_7))
                                    · rcases e43 G with r5_7|b5_7
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 98146285789440 2 3 8 9 11 6 7 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_10 (r10_2 G r2_10))
                                        · exact Or.inr (fast10 132668691054625 0 1 5 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                      · rcases e28 G with r3_4|b3_4
                                        · rcases e50 G with r6_10|b6_10
                                          · exact Or.inl (fast9 95947830862080 2 3 8 9 11 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7))
                                          · exact Or.inr (fast10 5722885130785 0 1 9 8 10 6 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 443542968865 0 1 5 7 6 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 151158525263905 0 1 5 4 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e50 G with r6_10|b6_10
                              · rcases e29 G with r3_5|b3_5
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 59992108730145 0 1 11 4 5 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 164939636950305 0 1 8 3 2 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 59375898365985 0 1 11 4 5 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 436060072225 0 1 5 4 8 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 663442642465 0 1 4 5 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 8068502129185 0 1 5 4 9 8 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                            · exact Or.inr (fast10 76375658793505 0 1 4 11 10 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                      · exact Or.inr (fast10 436060068385 0 1 5 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · rcases e23 G with r2_7|b2_7
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 167140346840865 0 1 8 3 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e31 G with r3_7|b3_7
                      · rcases e22 G with r2_6|b2_6
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 53430550820385 0 1 11 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 123435370225920 2 3 8 9 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                            · rcases e29 G with r3_5|b3_5
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 52777724769825 0 1 11 7 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 158331943736865 0 1 4 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 123370945716480 2 3 9 8 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                                      · rcases e11 G with r1_3|b1_3
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 158846764987425 0 1 3 2 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                          · rcases e51 G with r6_11|b6_11
                                            · rcases e41 G with r4_11|b4_11
                                              · rcases e45 G with r5_9|b5_9
                                                · exact Or.inl (fast9 123435620901120 2 3 8 9 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                                                · rcases e3 G with r0_5|b0_5
                                                  · exact Or.inl (fast9 123147006784545 0 1 3 2 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                                  · rcases e27 G with r2_11|b2_11
                                                    · rcases e59 G with r9_11|b9_11
                                                      · rcases e44 G with r5_8|b5_8
                                                        · exact Or.inl (fast9 123371196391680 2 3 9 8 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                                                        · rcases e4 G with r0_6|b0_6
                                                          · exact Or.inl (fast9 105555419281185 0 1 3 5 4 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_2 G r2_11) r2_7 (r7_6 G) (r6_0 G r0_6))
                                                          · rcases e28 G with r3_4|b3_4
                                                            · rcases e5 G with r0_7|b0_7
                                                              · exact Or.inl (fast9 105555671922465 0 1 3 4 5 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_2 G r2_11) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                              · rcases e34 G with r3_10|b3_10
                                                                · rcases e42 G with r5_6|b5_6
                                                                  · exact Or.inl (fast9 158331125117985 0 1 3 2 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                                  · rcases e43 G with r5_7|b5_7
                                                                    · exact Or.inl (fast9 158331376776225 0 1 3 2 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                                    · rcases e1 G with r0_3|b0_3
                                                                      · rcases e48 G with r6_8|b6_8
                                                                        · exact Or.inl (fast9 158910937838625 0 1 3 2 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                        · rcases e52 G with r7_8|b7_8
                                                                          · exact Or.inl (fast9 158911189496865 0 1 3 2 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                          · rcases e14 G with r1_6|b1_6
                                                                            · exact Or.inl (fast9 111050733622305 0 1 6 2 10 11 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                                                            · rcases e15 G with r1_7|b1_7
                                                                              · exact Or.inl (fast9 111051488597025 0 1 7 2 10 11 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                                                              · rcases e20 G with r2_4|b2_4
                                                                                · exact Or.inl (fast9 158331943859745 0 1 3 5 4 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                                                                · exact Or.inr (fast10 8067081636385 0 1 6 7 9 8 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                                                      · rcases e24 G with r2_8|b2_8
                                                                        · exact Or.inl (fast9 158910904284705 0 1 3 6 7 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                        · exact Or.inr (fast10 517095008545 0 1 4 5 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                                                · exact Or.inr (fast10 9239884175905 0 1 4 6 7 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                                            · exact Or.inr (fast10 362760673825 0 1 5 8 9 6 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                                      · exact Or.inr (fast10 151158776922145 0 1 5 4 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 167569558538785 0 1 4 6 7 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 93022670159905 0 1 5 10 11 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 111714368684065 0 1 4 5 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 663443878465 0 2 3 1 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 92868336812065 0 1 5 10 11 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                              · exact Or.inr (fast10 289466194465 0 1 8 9 6 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 5723201669665 0 1 9 8 10 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · exact Or.inr (fast10 4834106317345 0 1 5 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 5723453327905 0 1 9 8 10 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
            · rcases e17 G with r1_9|b1_9
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 167333620369185 0 1 9 3 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                · exact Or.inr (fast10 76375661742625 0 1 5 11 10 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · exact Or.inr (fast10 150883618127905 0 1 9 6 7 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · rcases e21 G with r2_5|b2_5
          · rcases e28 G with r3_4|b3_4
            · rcases e3 G with r0_5|b0_5
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 158701308625665 0 5 2 3 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 167422122485505 0 5 4 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 167127464232705 0 5 4 3 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 57610946939425 0 1 11 10 8 9 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · exact Or.inr (fast10 57610672341025 0 1 11 10 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 57608514345505 0 1 11 10 8 9 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 57608523745825 0 1 11 10 8 9 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
      · rcases e52 G with r7_8|b7_8
        · rcases e47 G with r5_11|b5_11
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 115673409265920 2 3 9 8 7 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10))
            · exact Or.inr (fast10 6004501944865 0 1 5 4 10 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 76373245860385 0 1 5 11 10 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 508285983265 0 1 5 4 7 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 516842363425 0 1 5 4 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 186334307418145 0 1 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_819 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b2_10 : G.blue 2 10) (r7_9 : G.red 7 9) (r6_8 : G.red 6 8) (r0_11 : G.red 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · rcases e10 G with r1_2|b1_2
    · exact Or.inl (fast9 158701306528545 0 1 2 3 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
    · rcases e45 G with r5_9|b5_9
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 158701310902305 0 1 4 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
        · rcases e31 G with r3_7|b3_7
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 167487138631680 3 7 6 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 158628010164225 0 4 5 9 8 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_0 G r0_11))
              · rcases e7 G with r0_9|b0_9
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 53284530888960 2 3 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 167552378499105 0 1 8 6 7 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 167277500593665 0 9 8 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 167350800248865 0 1 9 8 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 150994464215040 3 7 6 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10))
                              · exact Or.inr (fast10 111276563302945 0 1 9 8 10 11 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                            · exact Or.inr (fast10 5722919798305 0 1 9 8 10 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e47 G with r5_11|b5_11
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 158811591566625 0 1 7 6 2 3 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 158699855757345 0 1 7 3 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 92978265745185 0 1 7 10 11 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_9 (r9_0 G r0_9))
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 92978266202145 0 1 7 10 11 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 92875329134625 0 1 7 10 11 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 158764347359265 0 1 7 6 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 8066119797025 0 1 5 4 9 8 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_0 G b0_6))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 158764338546465 0 1 7 6 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 8351114332705 0 1 5 4 6 7 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 158554707232545 0 1 9 8 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 158626933147425 0 1 7 9 8 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 111274171566625 0 1 9 8 10 11 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_0 G b0_2))
                          · exact Or.inr (fast10 75868604622625 0 1 5 11 10 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e47 G with r5_11|b5_11
                          · rcases e39 G with r4_9|b4_9
                            · rcases e44 G with r5_8|b5_8
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 645410598945 0 1 3 7 6 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_0 G r0_9))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 158743124201505 0 1 6 7 3 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 53421968728320 2 3 11 7 6 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_2 G r2_9))
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 167286665314305 0 9 4 5 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 8068247729185 0 1 3 2 9 8 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                              · exact Or.inr (fast10 8827036867105 0 1 7 6 4 5 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 9239347436065 0 1 7 6 4 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 131942274406945 0 1 7 6 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 9238561987105 0 1 5 4 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · rcases e23 G with r2_7|b2_7
                  · rcases e47 G with r5_11|b5_11
                    · rcases e30 G with r3_6|b3_6
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 123507749495040 2 3 6 8 9 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 132304645136640 2 3 6 8 9 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 158837646569505 0 1 3 7 6 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 9523922547745 0 1 3 2 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 9522029815585 0 1 5 4 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e15 G with r1_7|b1_7
                        · rcases e30 G with r3_6|b3_6
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 167126580483105 0 1 7 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 158691263741985 0 1 7 8 9 5 4 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 5126166545185 0 1 2 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 9522029815585 0 1 5 4 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 132668123840545 0 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 132667251442465 0 1 2 3 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 9523640403745 0 1 5 4 6 7 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e17 G with r1_9|b1_9
            · rcases e6 G with r0_8|b0_8
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 167479085563905 0 8 6 7 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e47 G with r5_11|b5_11
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 123370344096000 2 3 9 8 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 158563872079905 0 1 9 5 4 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e50 G with r6_10|b6_10
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 129949697114145 0 1 9 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 109441470984225 0 1 10 6 7 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 105799942689825 0 1 9 2 3 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                              · exact Or.inr (fast10 3661611300385 0 1 10 8 9 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                        · exact Or.inr (fast10 6620812974625 0 1 5 4 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 75868570819105 0 1 5 11 10 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 9940252260385 0 1 5 4 6 7 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_0 G b0_8))
            · exact Or.inr (fast10 9523354101520 1 5 4 6 7 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
      · rcases e15 G with r1_7|b1_7
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 167560431562785 0 1 7 6 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e4 G with r0_6|b0_6
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 92875329134625 0 1 7 10 11 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
              · rcases e16 G with r1_8|b1_8
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 158764338546465 0 1 7 6 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 8351114332705 0 1 5 4 6 7 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                · exact Or.inr (fast10 10185638021665 0 1 8 9 5 4 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
            · exact Or.inr (fast10 6004541047585 0 1 2 3 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 10411879762465 0 1 7 6 4 5 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_0 G b0_2))
  · rcases e39 G with r4_9|b4_9
    · rcases e54 G with r7_10|b7_10
      · rcases e31 G with r3_7|b3_7
        · rcases e10 G with r1_2|b1_2
          · exact Or.inl (fast9 158701306528545 0 1 2 3 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 167424102170625 0 5 4 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e17 G with r1_9|b1_9
              · rcases e52 G with r7_8|b7_8
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 167333905581345 0 1 9 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 167483331182625 0 1 8 7 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 158756285478945 0 1 8 6 7 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 158756294295585 0 1 8 6 7 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 158757145608225 0 1 8 5 4 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 632441820705 0 1 8 7 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 167552378929185 0 1 8 6 7 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 632777367585 0 1 8 6 7 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                                        · rcases e15 G with r1_7|b1_7
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 167560431562785 0 1 7 6 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e5 G with r0_7|b0_7
                                              · rcases e42 G with r5_6|b5_6
                                                · exact Or.inl (fast9 167140604117025 0 1 8 6 5 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e23 G with r2_7|b2_7
                                                  · exact Or.inl (fast9 167415409301025 0 1 8 9 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e11 G with r1_3|b1_3
                                                    · exact Or.inl (fast9 167424099889185 0 1 3 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                                    · exact Or.inr (fast10 167127221220385 0 1 3 2 7 6 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 113252538794785 0 1 2 3 5 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 131942278849825 0 1 7 6 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 167415509962785 0 1 8 9 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 92361252758305 0 1 2 10 11 3 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 76373253751585 0 1 2 11 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 132667314234625 0 5 4 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 92372006954785 0 1 8 10 11 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 75894096474625 0 2 3 11 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · rcases e22 G with r2_6|b2_6
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 92875329511680 2 3 7 10 11 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                  · exact Or.inr (fast10 146458395899425 0 1 9 8 10 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 132667314234640 1 5 4 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
        · exact Or.inr (fast10 150634790943265 0 1 5 4 6 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
      · exact Or.inr (fast10 148435767695905 0 1 5 4 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 148803440384545 0 1 5 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))

theorem b910_820 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b2_10 : G.blue 2 10) (r7_9 : G.red 7 9) (r6_8 : G.red 6 8) (b0_11 : G.blue 0 11) (r3_7 : G.red 3 7) (r3_4 : G.red 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e45 G with r5_9|b5_9
  · rcases e27 G with r2_11|b2_11
    · exact Or.inl (fast9 158701310910720 2 3 4 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_2 G r2_11))
    · rcases e54 G with r7_10|b7_10
      · rcases e30 G with r3_6|b3_6
        · rcases e52 G with r7_8|b7_8
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 93013543096320 3 4 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9))
            · rcases e15 G with r1_7|b1_7
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 434674102305 0 1 7 6 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 507704328225 0 1 7 3 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 9159343284480 2 3 6 8 9 5 4 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_2 G r2_7))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 132304645136640 2 3 6 8 9 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 151047294431265 0 1 3 4 5 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 141100738617600 2 3 6 8 9 5 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_2 G r2_7))
                              · rcases e17 G with r1_9|b1_9
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 452990349345 0 1 3 4 5 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 158701310910480 1 3 4 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_1 G r1_11))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 444937285665 0 1 3 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 150931428741120 3 4 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10))
                                        · exact Or.inr (fast10 59376471135265 0 1 11 2 3 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 434672013345 0 1 7 6 8 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 146458392570145 0 1 9 8 10 4 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e59 G with r9_11|b9_11
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 653762322465 0 1 7 5 4 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 111052980892705 0 1 3 2 10 11 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                              · exact Or.inr (fast10 146741862741025 0 1 3 2 10 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 97482879480865 0 1 3 2 11 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 92978266202145 0 1 7 10 11 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                        · exact Or.inr (fast10 92361279039265 0 1 5 10 11 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                      · exact Or.inr (fast10 9523640403745 0 1 5 4 6 7 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 167424103157760 3 4 5 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11))
                · exact Or.inr (fast10 183619320911905 0 1 7 6 4 5 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 167157530102305 0 1 5 4 6 7 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
        · rcases e7 G with r0_9|b0_9
          · rcases e24 G with r2_8|b2_8
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 53421960890145 0 1 11 7 6 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
              · rcases e37 G with r4_7|b4_7
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3952444008225 0 1 10 7 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150793986520065 0 9 3 2 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 93013540020480 2 3 4 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 645055940385 0 1 7 4 5 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 185818882257505 0 2 3 6 7 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 11583614117665 0 1 5 4 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 57196220488225 0 1 11 10 8 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 185818911373345 0 1 5 4 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 185851912152865 0 1 5 4 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 9522029815585 0 1 5 4 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · rcases e11 G with r1_3|b1_3
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 150931428741120 3 4 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10))
          · exact Or.inr (fast10 183620139780385 0 1 5 4 6 7 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 185819735667265 0 2 3 1 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e15 G with r1_7|b1_7
    · rcases e22 G with r2_6|b2_6
      · rcases e54 G with r7_10|b7_10
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 6014720221440 2 3 4 5 10 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 88478092304640 2 3 4 5 11 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
            · rcases e11 G with r1_3|b1_3
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 10404642173985 0 1 3 2 6 8 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_0 G r0_10))
                · rcases e5 G with r0_7|b0_7
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 434674102305 0 1 7 6 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                    · rcases e17 G with r1_9|b1_9
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 238779973665 0 1 9 3 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 148659824381985 0 1 9 8 3 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 140963326490145 0 1 9 8 6 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 582337381665 0 1 4 3 2 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                · exact Or.inr (fast10 183987813455905 0 1 4 5 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 132240264671265 0 1 3 9 8 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                            · exact Or.inr (fast10 113284144732705 0 1 5 4 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · rcases e35 G with r3_11|b3_11
                        · rcases e52 G with r7_8|b7_8
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 73704172181025 0 1 10 11 3 2 6 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 r6_8 (r8_7 G r7_8) (r7_0 G r0_7))
                            · rcases e49 G with r6_9|b6_9
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 509361795105 0 1 3 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 132240264671265 0 1 3 9 8 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 150856554383905 0 1 9 8 5 4 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e29 G with r3_5|b3_5
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 76383460204800 2 3 4 11 10 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                                    · rcases e43 G with r5_7|b5_7
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 92876134621440 2 3 4 10 11 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                                        · rcases e2 G with r0_4|b0_4
                                          · exact Or.inl (fast9 27741729825 0 1 3 2 6 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_8 (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e32 G with r3_8|b3_8
                                            · rcases e12 G with r1_4|b1_4
                                              · exact Or.inl (fast9 582337381665 0 1 4 3 2 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                              · rcases e23 G with r2_7|b2_7
                                                · rcases e30 G with r3_6|b3_6
                                                  · rcases e58 G with r9_10|b9_10
                                                    · exact Or.inl (fast9 9305398981665 0 1 3 2 6 8 9 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                                    · rcases e7 G with r0_9|b0_9
                                                      · exact Or.inl (fast9 654451160865 0 1 3 4 5 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                      · rcases e39 G with r4_9|b4_9
                                                        · exact Or.inl (fast9 436216476705 0 1 3 2 8 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_0 G r0_7))
                                                        · rcases e34 G with r3_10|b3_10
                                                          · rcases e59 G with r9_11|b9_11
                                                            · exact Or.inl (fast9 141246794314785 0 1 3 2 6 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                                            · rcases e1 G with r0_3|b0_3
                                                              · rcases e19 G with r1_11|b1_11
                                                                · exact Or.inl (fast9 53358895318305 0 1 11 3 2 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                                · rcases e37 G with r4_7|b4_7
                                                                  · rcases e27 G with r2_11|b2_11
                                                                    · exact Or.inl (fast9 132240164009505 0 1 3 9 8 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                                                    · exact Or.inr (fast10 167568236349985 0 1 5 4 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                                                  · exact Or.inr (fast10 167569317363745 0 1 4 7 6 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                              · exact Or.inr (fast10 97199409309985 0 1 4 5 11 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                                          · exact Or.inr (fast10 9238561987105 0 1 5 4 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 186161167562785 0 1 4 5 9 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 186163046582305 0 1 4 5 9 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 11437585238305 0 1 5 4 6 9 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_0 G b0_10))
                                      · exact Or.inr (fast10 150840667474465 0 1 9 6 7 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 186023697283105 0 1 9 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186259934021665 0 1 5 4 6 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186059967496225 0 1 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 582337381665 0 1 4 3 2 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                          · exact Or.inr (fast10 183987813455905 0 1 4 5 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e24 G with r2_8|b2_8
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 76520865603600 1 3 4 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                        · exact Or.inr (fast10 130041563840545 0 1 5 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 186260439435265 0 7 6 4 5 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 111276855918625 0 1 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e4 G with r0_6|b0_6
                · rcases e39 G with r4_9|b4_9
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 516352791585 0 1 7 2 3 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                    · exact Or.inr (fast10 185818916795425 0 1 3 2 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 181926234698785 0 1 3 2 10 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 6004541043745 0 1 3 2 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
        · rcases e16 G with r1_8|b1_8
          · rcases e35 G with r3_11|b3_11
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 434674102305 0 1 7 6 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 151067757146145 0 1 7 6 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e25 G with r2_9|b2_9
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 434664736545 0 1 7 6 8 9 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_0 G r0_4))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 150994457490960 1 7 6 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e11 G with r1_3|b1_3
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 111091346776080 1 3 4 5 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_1 G r1_8))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 148473312072720 1 7 6 2 3 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_1 G r1_8))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 123516967990305 0 1 3 2 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 140776738018320 1 7 6 2 3 4 5 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_1 G r1_8))
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 123799831852065 0 1 3 2 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e30 G with r3_6|b3_6
                                        · rcases e1 G with r0_3|b0_3
                                          · exact Or.inl (fast9 141180742440225 0 1 7 6 2 9 8 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 590394631440 1 3 4 5 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8))
                                            · exact Or.inr (fast10 9523926737665 0 3 2 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 9522029815585 0 1 5 4 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 7732639078945 0 1 5 4 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 185819735667265 0 2 3 1 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 113548352684065 0 1 5 9 8 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                  · exact Or.inr (fast10 8351114332705 0 1 5 4 6 7 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
            · exact Or.inr (fast10 183620139784225 0 1 5 4 6 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 10185638021665 0 1 8 9 5 4 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
      · rcases e19 G with r1_11|b1_11
        · rcases e1 G with r0_3|b0_3
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 57755868106785 0 1 11 10 7 6 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
            · rcases e24 G with r2_8|b2_8
              · rcases e16 G with r1_8|b1_8
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 57213801887760 1 7 11 10 5 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_1 G r1_8))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 113263992410145 0 1 8 6 7 11 10 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_0 G r0_3))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 53284521941025 0 1 11 7 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 186332948465185 0 1 5 4 6 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186105350981665 0 1 8 9 5 4 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) b2_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186116085909025 0 1 5 9 8 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186332934906625 0 3 2 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 57608555203105 0 1 11 10 8 9 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_0 G b0_2))
    · exact Or.inr (fast10 10411879762465 0 1 7 6 4 5 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_0 G b0_2))

theorem b910_821 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b2_10 : G.blue 2 10) (r7_9 : G.red 7 9) (r6_8 : G.red 6 8) (b0_11 : G.blue 0 11) (r3_7 : G.red 3 7) (b3_4 : G.blue 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e17 G with r1_9|b1_9
  · rcases e24 G with r2_8|b2_8
    · rcases e43 G with r5_7|b5_7
      · rcases e59 G with r9_11|b9_11
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 150858310378785 0 1 9 8 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 225226351905 0 1 9 8 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
            · rcases e45 G with r5_9|b5_9
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 130331592433920 2 3 7 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                · rcases e30 G with r3_6|b3_6
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 150793986520080 1 9 3 2 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 130331911921920 2 3 6 7 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 123734842548480 2 3 6 7 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 371787532065 0 1 4 5 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_0 G r0_7))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 208713119265 0 1 9 5 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 70607517537825 0 1 9 11 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 225880073505 0 1 9 8 2 3 6 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_5 G r5_6) r5_7 (r7_0 G r0_7))
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e54 G with r7_10|b7_10
                                        · rcases e23 G with r2_7|b2_7
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 580736013345 0 1 7 2 3 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                            · rcases e7 G with r0_9|b0_9
                                              · rcases e16 G with r1_8|b1_8
                                                · exact Or.inl (fast9 633348314145 0 1 8 2 3 6 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
                                                · rcases e52 G with r7_8|b7_8
                                                  · rcases e58 G with r9_10|b9_10
                                                    · rcases e19 G with r1_11|b1_11
                                                      · exact Or.inl (fast9 53430584370465 0 1 11 7 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                                      · rcases e49 G with r6_9|b6_9
                                                        · rcases e37 G with r4_7|b4_7
                                                          · rcases e47 G with r5_11|b5_11
                                                            · exact Or.inl (fast9 123734843531520 2 3 6 7 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                                                            · rcases e25 G with r2_9|b2_9
                                                              · rcases e21 G with r2_5|b2_5
                                                                · exact Or.inl (fast9 619420349985 0 1 7 4 5 2 3 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 r6_9 (r9_0 G r0_9))
                                                                · rcases e27 G with r2_11|b2_11
                                                                  · exact Or.inl (fast9 132560743061025 0 1 7 6 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                                                  · rcases e4 G with r0_6|b0_6
                                                                    · exact Or.inl (fast9 413278701345 0 1 7 4 5 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_0 G r0_6))
                                                                    · exact Or.inr (fast10 92372039398945 0 1 8 10 11 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_0 G b0_6))
                                                              · exact Or.inr (fast10 167568159753505 0 1 4 3 2 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                          · exact Or.inr (fast10 148435233905185 0 1 4 7 6 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                                        · exact Or.inr (fast10 148803504282145 0 1 4 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 146522820408865 0 1 8 9 10 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 148461249075745 0 1 4 6 7 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 132667248239905 0 1 5 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 185819201750305 0 1 4 3 2 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 183620140767265 0 1 4 5 6 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                                      · exact Or.inr (fast10 183619320911905 0 1 7 6 4 5 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 183987812472865 0 1 5 4 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e11 G with r1_3|b1_3
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 641938240545 0 1 3 2 8 6 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 573219812385 0 1 3 2 8 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 499919692560 1 3 2 8 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                                        · rcases e4 G with r0_6|b0_6
                                          · exact Or.inl (fast9 436097528865 0 1 3 2 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                                          · rcases e54 G with r7_10|b7_10
                                            · exact Or.inl (fast9 149071419417360 1 3 2 8 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 71023312511760 1 3 2 11 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                                              · exact Or.inr (fast10 75869141366305 0 1 5 11 10 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 149159922652705 0 1 5 4 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 132667248236065 0 1 5 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 185818057832545 0 7 6 4 5 1 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 95140659331105 0 1 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e15 G with r1_7|b1_7
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 149070312138000 1 7 6 8 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 74321456293665 0 1 10 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 130331593416960 2 3 7 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                              · rcases e57 G with r8_11|b8_11
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 654181623585 0 1 4 5 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 507621426465 0 1 7 3 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 443192481825 0 1 7 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 132586445751585 0 1 7 3 2 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                          · rcases e52 G with r7_8|b7_8
                                            · rcases e16 G with r1_8|b1_8
                                              · exact Or.inl (fast9 632979674145 0 1 8 2 3 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                                              · exact Or.inr (fast10 5785466271265 0 1 8 9 10 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                            · exact Or.inr (fast10 186398980390945 0 1 4 3 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                    · rcases e52 G with r7_8|b7_8
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 93004027168545 0 1 7 10 11 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 6895436012065 0 1 4 9 8 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 5525345638945 0 1 4 5 10 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                · rcases e25 G with r2_9|b2_9
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e52 G with r7_8|b7_8
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 572112533025 0 1 7 6 8 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                        · rcases e39 G with r4_9|b4_9
                                          · rcases e1 G with r0_3|b0_3
                                            · exact Or.inl (fast9 443192481825 0 1 7 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                            · rcases e16 G with r1_8|b1_8
                                              · exact Or.inl (fast9 632979674145 0 1 8 2 3 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                                              · exact Or.inr (fast10 75879332541985 0 1 8 11 10 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 132310765967905 0 1 5 4 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 185853807972385 0 1 5 4 3 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 186332965261345 0 1 5 4 3 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186332864599585 0 1 5 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 9522029815585 0 1 5 4 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 185818882257505 0 2 3 6 7 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185818911373345 0 1 5 4 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e19 G with r1_11|b1_11
                · rcases e30 G with r3_6|b3_6
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 167264622424080 1 9 3 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_3 G r3_9) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 53084050970145 0 1 11 9 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 158481616753680 1 9 8 2 3 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_1 G r1_11))
                          · exact Or.inr (fast10 130038728530465 0 1 5 9 8 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 130038728661025 0 1 5 9 8 10 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_0 G b0_4))
                  · exact Or.inr (fast10 186332934910465 0 2 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 57608404245025 0 1 11 10 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 184271280297505 0 1 5 4 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 185818626291745 0 1 5 7 6 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e42 G with r5_6|b5_6
      · rcases e58 G with r9_10|b9_10
        · rcases e15 G with r1_7|b1_7
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 370298929185 0 1 7 3 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
            · rcases e23 G with r2_7|b2_7
              · rcases e30 G with r3_6|b3_6
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 113801924256000 2 3 6 5 4 11 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_2 G r2_7))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 57828100603920 1 7 11 10 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 653495972880 1 7 3 2 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 620711077665 0 1 4 5 6 3 2 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_9 (r9_0 G r0_9))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 653730988065 0 1 7 3 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 10476331226145 0 1 7 2 3 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 132560776614945 0 1 7 2 3 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 653764088865 0 1 7 2 3 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 r5_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e37 G with r4_7|b4_7
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 620145100065 0 1 6 3 2 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                                          · exact Or.inr (fast10 185851880695585 0 1 6 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 169326807500065 0 1 5 3 2 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169831731250465 0 1 4 3 2 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e35 G with r3_11|b3_11
                            · rcases e11 G with r1_3|b1_3
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 10446810657825 0 1 3 2 7 6 5 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) r5_9 r9_10 (r10_0 G r0_10))
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 507972756240 1 3 2 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 581272876065 0 1 3 2 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 167607967687440 1 3 2 7 6 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) r5_9 r9_10 (r10_11 G) (r11_1 G r1_11))
                                      · exact Or.inr (fast10 132667250324065 0 2 3 4 5 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 132667250455105 0 2 3 1 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 132667248239905 0 1 5 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 130038728530465 0 1 5 9 8 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 185851912152865 0 1 5 4 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 185853522741025 0 1 5 4 6 7 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 185852697601825 0 1 7 6 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186397289109025 0 1 5 4 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e15 G with r1_7|b1_7
        · rcases e52 G with r7_8|b7_8
          · rcases e49 G with r6_9|b6_9
            · rcases e51 G with r6_11|b6_11
              · rcases e23 G with r2_7|b2_7
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 151046332634145 0 1 7 2 3 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e14 G with r1_6|b1_6
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 148797313277985 0 1 6 8 9 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e54 G with r7_10|b7_10
                          · rcases e59 G with r9_11|b9_11
                            · rcases e2 G with r0_4|b0_4
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 113594428096545 0 1 6 7 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 344730461985 0 1 6 7 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 434924777505 0 1 6 7 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 123558752243745 0 1 6 7 3 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 443514703905 0 1 6 7 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 76447784435745 0 1 6 11 10 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                          · exact Or.inr (fast10 186332864730145 0 1 5 2 3 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 105915822938145 0 1 6 8 9 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 113594429079585 0 1 6 7 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 344731445025 0 1 6 7 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 123558753226785 0 1 6 7 3 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e45 G with r5_9|b5_9
                                          · exact Or.inl (fast9 76447793283105 0 1 6 11 10 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 186113821537825 0 1 5 9 8 2 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 9159344259105 0 1 6 8 9 4 5 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 363251238945 0 1 6 8 9 4 5 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_0 G r0_7))
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 363251269665 0 1 6 8 9 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 53212832888865 0 1 11 6 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_0 G r0_7))
                                            · rcases e30 G with r3_6|b3_6
                                              · rcases e7 G with r0_9|b0_9
                                                · exact Or.inl (fast9 149054206002465 0 1 6 3 2 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                · exact Or.inr (fast10 57900461873185 0 1 11 10 3 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 185851912152865 0 1 5 4 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 186186835724065 0 1 5 4 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 169904614692385 0 1 5 4 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 363251238945 0 1 6 8 9 4 5 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_0 G r0_7))
                              · exact Or.inr (fast10 185819733578785 0 1 5 2 3 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186186835724065 0 1 5 4 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 185851879712545 0 1 6 5 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185852416583425 0 7 6 5 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 185853522741025 0 1 5 4 6 7 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e1 G with r0_3|b0_3
                · rcases e58 G with r9_10|b9_10
                  · rcases e37 G with r4_7|b4_7
                    · rcases e25 G with r2_9|b2_9
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 207575488545 0 1 9 6 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 298342425345 0 3 2 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 95040160438305 0 1 6 7 11 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                              · exact Or.inr (fast10 185851879712545 0 1 6 5 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186332864730145 0 1 5 2 3 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186332864599585 0 1 5 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 131981496289825 0 1 5 4 7 6 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_0 G b0_2))
                  · exact Or.inr (fast10 186397289109025 0 1 5 4 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 113284144736545 0 1 5 4 6 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 186259934021665 0 1 5 4 6 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 185849227773985 0 1 5 4 6 7 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 185852697601825 0 1 7 6 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 186332866687585 0 2 3 4 5 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_822 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b2_10 : G.blue 2 10) (r7_9 : G.red 7 9) (b6_8 : G.blue 6 8) (r3_11 : G.red 3 11) (r9_11 : G.red 9 11) (r0_3 : G.red 0 3) (r4_7 : G.red 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e17 G with r1_9|b1_9
  · rcases e21 G with r2_5|b2_5
    · exact Or.inl (fast9 70576252557345 0 1 9 11 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
    · rcases e46 G with r5_10|b5_10
      · exact Or.inl (fast9 148641308577825 0 1 9 7 4 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
      · rcases e19 G with r1_11|b1_11
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 140962711375905 0 1 9 8 5 4 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
          · rcases e39 G with r4_9|b4_9
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 53053164460065 0 1 11 9 4 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 148641671319585 0 1 9 4 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                · rcases e32 G with r3_8|b3_8
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 105778343596065 0 1 9 8 3 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 140945632038945 0 1 9 4 5 6 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 106069636780065 0 1 6 7 4 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 105761573651745 0 1 9 3 2 11 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_4 G r4_11) r4_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 123353075914785 0 1 9 5 4 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                · rcases e15 G with r1_7|b1_7
                                  · rcases e34 G with r3_10|b3_10
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 123558429038625 0 1 7 5 4 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 r9_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 158699847186465 0 1 7 4 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                                        · rcases e30 G with r3_6|b3_6
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 88404117461025 0 1 7 4 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 186259902564385 0 1 6 4 5 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 186113921677345 0 1 5 9 8 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 9238530529825 0 1 6 4 5 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 10411879762465 0 1 7 6 4 5 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_0 G b0_2))
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 53293034606625 0 1 11 7 4 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                              · exact Or.inr (fast10 167568204892705 0 1 6 4 5 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 57520215724065 0 1 11 10 9 4 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                          · exact Or.inr (fast10 95073550469665 0 1 5 4 11 10 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_0 G b0_2))
                        · exact Or.inr (fast10 94588202424865 0 1 5 4 11 10 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e57 G with r8_11|b8_11
                      · rcases e15 G with r1_7|b1_7
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 88374119995425 0 1 7 6 11 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 88374128381985 0 1 7 6 11 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 88442848960545 0 1 7 6 11 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 88404184307745 0 1 7 6 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 88186248271905 0 1 9 8 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                    · rcases e9 G with r0_11|b0_11
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 109432629399585 0 1 10 7 6 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 3317739116065 0 1 10 8 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 185853556049185 0 1 5 3 2 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 7732639078945 0 1 5 4 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 7731820206625 0 1 7 6 4 5 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 129776819149345 0 1 5 4 6 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 113284144732705 0 1 5 4 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e54 G with r7_10|b7_10
              · rcases e51 G with r6_11|b6_11
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 88169078341665 0 1 9 3 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 111258024056865 0 1 9 7 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e5 G with r0_7|b0_7
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 123379780699425 0 1 9 3 2 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 88186692329505 0 1 9 8 11 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 88186684991265 0 1 9 8 11 3 2 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_7 (r7_0 G r0_7))
                              · rcases e15 G with r1_7|b1_7
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 88186248271905 0 1 9 8 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 109432629399585 0 1 10 7 6 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 3879809385505 0 1 10 2 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 7177773843745 0 1 7 6 2 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 8068787341345 0 1 5 4 9 8 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_2 G b2_10) b2_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e34 G with r3_10|b3_10
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 88404184307745 0 1 7 6 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 132166176509985 0 1 9 8 7 6 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                              · exact Or.inr (fast10 150664855685665 0 1 5 4 6 7 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                          · exact Or.inr (fast10 131967252470305 0 1 5 4 6 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 7177773843745 0 1 7 6 2 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 151002581043745 0 1 5 4 9 8 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
              · exact Or.inr (fast10 10267240172065 0 1 5 4 9 8 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
        · rcases e29 G with r3_5|b3_5
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 92566754660385 0 1 9 10 11 7 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
            · exact Or.inr (fast10 57544099236385 0 1 11 10 9 8 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
          · exact Or.inr (fast10 57196189030945 0 1 11 10 8 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
  · rcases e47 G with r5_11|b5_11
    · rcases e28 G with r3_4|b3_4
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 123696188854305 0 1 6 7 4 5 11 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_0 G r0_3))
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 141026601111585 0 1 8 9 7 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_0 G r0_3))
          · rcases e9 G with r0_11|b0_11
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 158674891260705 0 1 2 3 9 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
              · rcases e51 G with r6_11|b6_11
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 158765483761665 0 3 4 5 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 158692071121665 0 3 2 8 9 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 88551324852225 0 3 4 5 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 88512670175265 0 1 4 5 11 6 7 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_3 G r3_9) (r3_0 G r0_3))
                            · rcases e15 G with r1_7|b1_7
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 158699855757345 0 1 7 3 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 106133747699745 0 1 7 4 5 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 88374127398945 0 1 7 6 11 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 151075530476065 0 1 6 4 5 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                              · rcases e45 G with r5_9|b5_9
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 158880847241985 0 3 2 6 7 4 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 r9_11 (r11_0 G r0_11))
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 115747341864960 3 4 5 9 8 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_3 G r3_10))
                                      · exact Or.inr (fast10 8827036867105 0 1 7 6 4 5 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 150664036813345 0 1 7 6 4 5 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                · exact Or.inr (fast10 10411879762465 0 1 7 6 4 5 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_0 G b0_2))
                          · exact Or.inr (fast10 9940252260385 0 1 5 4 6 7 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (fast10 10121213512225 0 1 9 8 5 4 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
                · rcases e32 G with r3_8|b3_8
                  · rcases e45 G with r5_9|b5_9
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 167471097257985 0 3 4 5 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 158772866875425 0 1 7 4 5 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_0 G r0_11))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 88250998267905 0 3 8 9 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 158838632555265 0 3 2 5 4 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
                              · rcases e29 G with r3_5|b3_5
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 158331943740705 0 1 4 5 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · rcases e25 G with r2_9|b2_9
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 149053704986880 2 5 4 7 6 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                        · exact Or.inr (fast10 131962974280225 0 1 5 4 8 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 113902619986465 0 1 5 4 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 129763984579105 0 1 5 4 8 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 167156005618465 0 1 2 3 5 4 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                          · exact Or.inr (fast10 111274140109345 0 1 9 8 10 11 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                    · exact Or.inr (fast10 150920978893345 0 1 8 9 5 4 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                  · exact Or.inr (fast10 113284144732705 0 1 5 4 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e21 G with r2_5|b2_5
              · rcases e32 G with r3_8|b3_8
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 148723284844800 2 3 8 9 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 74218919596065 0 1 10 11 5 4 7 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 r7_9 (r9_3 G r3_9) (r3_0 G r0_3))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 106069323190305 0 1 7 4 5 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e25 G with r2_9|b2_9
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 111670281642240 2 3 6 7 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_2 G r2_9))
                              · rcases e44 G with r5_8|b5_8
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 92875993063680 2 3 4 10 11 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 95074479448320 2 3 4 7 11 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 158910625685760 2 3 6 7 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_2 G r2_11))
                                      · exact Or.inr (fast10 167632660859425 0 1 5 4 6 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                · exact Or.inr (fast10 10121213512225 0 1 9 8 5 4 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
                            · exact Or.inr (fast10 186324358531105 0 1 5 4 6 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186334270468705 0 2 3 6 7 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 94847651815680 2 3 8 9 11 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                      · exact Or.inr (fast10 10267240172065 0 1 5 4 9 8 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (fast10 185843322222625 0 1 5 4 6 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186040895014945 0 1 9 8 6 4 5 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e5 G with r0_7|b0_7
        · rcases e51 G with r6_11|b6_11
          · rcases e54 G with r7_10|b7_10
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 105843302879265 0 1 8 9 3 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_0 G r0_7))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 88512670175265 0 1 4 5 11 6 7 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_3 G r3_9) (r3_0 G r0_3))
                · rcases e9 G with r0_11|b0_11
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 158555031609345 0 3 9 8 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 53357788434465 0 1 11 6 7 4 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 52777975191585 0 1 11 6 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 53220349089825 0 1 11 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                            · rcases e50 G with r6_10|b6_10
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 53328734418465 0 1 11 5 4 2 3 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 158674891260705 0 1 2 3 9 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                                  · rcases e31 G with r3_7|b3_7
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 53366583816225 0 1 11 5 4 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 52778290747425 0 1 11 5 4 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                          · rcases e15 G with r1_7|b1_7
                                            · exact Or.inl (fast9 106133747699745 0 1 7 4 5 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 53327731003425 0 1 11 6 7 4 5 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_0 G r0_3))
                                              · exact Or.inr (fast10 662306252065 0 1 7 6 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                        · rcases e45 G with r5_9|b5_9
                                          · exact Or.inl (fast9 53327731003425 0 1 11 6 7 4 5 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 167374880073505 0 1 9 5 4 3 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 225608899105 0 1 9 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 53357993889825 0 1 11 5 4 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                · exact Or.inr (fast10 7325186475280 1 5 4 3 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e7 G with r0_9|b0_9
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 141357696230145 0 3 2 5 4 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 106173861995265 0 3 2 4 5 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 132560950993665 0 3 2 7 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 57543979735585 0 1 11 10 9 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 57198636370465 0 1 11 10 8 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                          · exact Or.inr (fast10 57900462990625 0 1 11 10 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 57197808097825 0 1 11 10 8 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 186040887703585 0 1 9 8 6 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 5722625055265 0 1 9 8 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 111274130709025 0 1 9 8 10 11 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 7733779912225 0 1 5 4 3 2 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 150856522926625 0 1 9 8 6 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))

theorem b910_823 (b0_2 : G.blue 0 2) (_b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b2_10 : G.blue 2 10) (r7_9 : G.red 7 9) (b6_8 : G.blue 6 8) (r3_11 : G.red 3 11) (_r9_11 : G.red 9 11) (r0_3 : G.red 0 3) (b4_7 : G.blue 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · rcases e47 G with r5_11|b5_11
    · rcases e34 G with r3_10|b3_10
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 88512418517025 0 1 4 5 11 7 6 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_0 G r0_3))
        · rcases e27 G with r2_11|b2_11
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 123434759657505 0 1 8 9 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
            · rcases e45 G with r5_9|b5_9
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 70851232342785 0 3 2 11 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 123490030098465 0 1 6 7 9 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 158700174516480 2 3 6 7 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_2 G r2_11))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 123515802558720 2 3 6 7 9 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 167470495637760 2 3 6 7 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11))
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 123489778440225 0 1 7 6 9 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                              · rcases e19 G with r1_11|b1_11
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 109472139724065 0 1 10 3 2 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 53397053002785 0 1 11 2 3 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 53397302894625 0 1 11 5 4 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                          · exact Or.inr (fast10 3317417155105 0 1 10 8 6 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 6619427145505 0 1 7 6 8 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 53190040522785 0 1 11 7 6 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 9523066922785 0 1 6 7 4 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 158846517715200 2 3 4 5 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_2 G r2_11))
                                    · exact Or.inr (fast10 57198068173345 0 1 11 10 8 6 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 57198059756065 0 1 11 10 8 6 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 150664604027425 0 1 5 4 7 6 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                    · rcases e17 G with r1_9|b1_9
                      · rcases e41 G with r4_11|b4_11
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 140945062858785 0 1 9 6 7 5 4 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_0 G r0_3))
                          · exact Or.inr (fast10 4413206455585 0 1 8 10 2 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 94588202424865 0 1 5 4 11 10 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 5723447260705 0 1 9 8 10 2 3 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
              · rcases e54 G with r7_10|b7_10
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 130018642532385 0 1 6 9 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                  · exact Or.inr (fast10 10412131420705 0 1 6 7 4 5 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (fast10 10267241155105 0 1 4 5 9 8 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
          · exact Or.inr (fast10 167157278444065 0 1 5 4 7 6 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
      · exact Or.inr (fast10 8827604081185 0 1 5 4 7 6 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · rcases e16 G with r1_8|b1_8
      · rcases e34 G with r3_10|b3_10
        · exact Or.inl (fast9 132230852677665 0 1 8 9 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
        · exact Or.inr (fast10 8827604081185 0 1 5 4 7 6 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 150647394929185 0 1 8 6 7 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
  · exact Or.inr (fast10 10412446976545 0 1 5 4 7 6 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_0 G b0_2))

theorem b910_824 (_b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b2_10 : G.blue 2 10) (r7_9 : G.red 7 9) (b6_8 : G.blue 6 8) (r3_11 : G.red 3 11) (_r9_11 : G.red 9 11) (b0_3 : G.blue 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e37 G with r4_7|b4_7
  · rcases e27 G with r2_11|b2_11
    · rcases e17 G with r1_9|b1_9
      · rcases e52 G with r7_8|b7_8
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 105761163724065 0 1 9 3 2 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
          · rcases e49 G with r6_9|b6_9
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 167333342880000 2 3 9 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
              · rcases e19 G with r1_11|b1_11
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 53191140529185 0 1 11 2 3 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 158468244080400 1 9 6 7 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_1 G r1_11))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150840660751905 0 1 9 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 92567433668385 0 1 9 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 92605937379105 0 1 9 10 11 3 2 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 r7_8 (r8_0 G r0_8))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 158468244076560 1 9 6 7 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_1 G r1_11))
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e41 G with r4_11|b4_11
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 158699586339600 1 7 2 3 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_1 G r1_11))
                                        · rcases e11 G with r1_3|b1_3
                                          · exact Or.inl (fast9 167607884129040 1 3 2 7 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_1 G r1_11))
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 105761695168545 0 1 9 5 4 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_0 G r0_7))
                                            · exact Or.inr (fast10 5526171169825 0 1 3 2 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 9939433388065 0 1 7 6 4 5 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_0 G b0_8))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 53191298798625 0 1 11 2 3 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_0 G r0_7))
                                      · exact Or.inr (fast10 129745211114785 0 1 5 3 2 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 95041586476065 0 1 3 2 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 6004541043745 0 1 3 2 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                                    · exact Or.inr (fast10 4834681430785 0 3 2 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 9302986500385 0 1 5 4 6 8 9 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e7 G with r0_9|b0_9
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 88581559759905 0 1 3 2 11 5 4 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_7 r7_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 8827610739745 0 1 3 2 7 6 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 9523640403745 0 1 5 4 6 7 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 75894340233505 0 1 5 11 10 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                · rcases e32 G with r3_8|b3_8
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 158773215985920 2 5 4 7 6 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_2 G r2_11))
                    · exact Or.inr (fast10 57196189034785 0 1 11 10 8 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 57204814734625 0 1 11 10 2 3 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 9238561990945 0 1 5 4 6 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 8827855743265 0 1 5 4 6 7 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
      · rcases e46 G with r5_10|b5_10
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 167350455640320 2 3 9 8 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
          · exact Or.inr (fast10 8827855743265 0 1 5 4 6 7 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 9019522984225 0 1 9 8 6 4 5 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
    · exact Or.inr (fast10 148459926890785 0 1 5 4 6 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
  · exact Or.inr (fast10 8827604085025 0 1 5 4 7 6 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))

theorem b910_825 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (_r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r0_9 : G.red 0 9) (r3_10 : G.red 3 10) (r2_8 : G.red 2 8) (r3_7 : G.red 3 7) (r4_9 : G.red 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e42 G with r5_6|b5_6
  · rcases e9 G with r0_11|b0_11
    · exact Or.inl (fast9 167264905293825 0 9 4 5 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e53 G with r7_9|b7_9
      · rcases e18 G with r1_10|b1_10
        · exact Or.inl (fast9 3918460895265 0 1 10 3 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_0 G r0_9))
        · rcases e29 G with r3_5|b3_5
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 57795351171105 0 1 11 10 3 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_5 r5_6 (r6_7 G) r7_9 (r9_0 G r0_9))
            · rcases e30 G with r3_6|b3_6
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 652923332385 0 1 4 5 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 167340621984000 2 8 9 4 5 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_3 G r3_6) r3_10 (r10_11 G) (r11_2 G r2_11))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 654820000545 0 1 2 3 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 73708205318400 2 3 10 11 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_2 G r2_8))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 74189123232000 2 3 10 11 5 4 9 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_7 G r7_9) r7_8 (r8_2 G r2_8))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 654532822785 0 4 5 3 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 637105873665 0 3 2 8 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_0 G r0_9))
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 3888109789440 2 3 10 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8))
                                  · exact Or.inr (fast10 148435767699745 0 1 5 4 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · rcases e45 G with r5_9|b5_9
                            · rcases e17 G with r1_9|b1_9
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 237921933345 0 1 9 5 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                · exact Or.inr (fast10 185818630464385 0 3 2 7 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 111276563302945 0 1 9 8 10 11 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                            · exact Or.inr (fast10 148805857249825 0 1 4 5 9 8 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_0 G b0_2))
                    · exact Or.inr (fast10 167157530102305 0 1 5 4 6 7 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
              · rcases e44 G with r5_8|b5_8
                · rcases e25 G with r2_9|b2_9
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 74288025903360 2 3 10 11 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_2 G r2_9))
                    · rcases e17 G with r1_9|b1_9
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 207895483425 0 1 9 2 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 113251117052545 0 2 3 6 7 11 10 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10) b1_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 111274147420705 0 1 9 8 10 11 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 179583722747425 0 1 10 8 9 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 111069870725665 0 1 5 8 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 73668730788385 0 1 10 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 186334559076385 0 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e16 G with r1_8|b1_8
    · rcases e25 G with r2_9|b2_9
      · rcases e47 G with r5_11|b5_11
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 111682042478625 0 1 8 3 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
          · exact Or.inr (fast10 113285469870625 0 1 5 6 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · rcases e49 G with r6_9|b6_9
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167415224758305 0 1 8 9 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e28 G with r3_4|b3_4
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 289467297825 0 1 8 9 6 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_0 G r0_5))
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 632978691105 0 1 8 2 3 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 7228437845025 0 1 8 2 3 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 7230443246625 0 1 8 2 3 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e53 G with r7_9|b7_9
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 7230694904865 0 1 8 2 3 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 496220132385 0 1 8 2 3 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                · rcases e17 G with r1_9|b1_9
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 130373866509345 0 1 8 2 3 10 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_0 G r0_9))
                                    · rcases e45 G with r5_9|b5_9
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 7228438828065 0 1 8 2 3 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 565064389665 0 1 8 2 3 4 5 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 57793088804385 0 1 11 10 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                            · rcases e11 G with r1_3|b1_3
                                              · rcases e30 G with r3_6|b3_6
                                                · rcases e2 G with r0_4|b0_4
                                                  · exact Or.inl (fast9 564621038625 0 1 8 2 3 6 7 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_0 G r0_4))
                                                  · rcases e35 G with r3_11|b3_11
                                                    · rcases e37 G with r4_7|b4_7
                                                      · exact Or.inl (fast9 633373873185 0 1 8 2 3 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                                      · rcases e44 G with r5_8|b5_8
                                                        · exact Or.inl (fast9 633629663265 0 1 8 5 4 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                                        · rcases e58 G with r9_10|b9_10
                                                          · exact Or.inl (fast9 167615400330000 1 8 2 3 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_1 G r1_11))
                                                          · exact Or.inr (fast10 130105703268385 0 1 5 8 9 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                                    · exact Or.inr (fast10 131944234116385 0 1 5 4 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 185819733452065 0 1 5 4 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 185819736650785 0 1 3 2 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 57795093222945 0 1 11 10 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 130041278106145 0 1 5 9 8 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 181645313769505 0 1 9 8 10 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 186334559076385 0 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 7732639078945 0 1 5 4 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e53 G with r7_9|b7_9
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 130373866509345 0 1 8 2 3 10 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_0 G r0_9))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 562799465505 0 1 8 2 3 4 5 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_0 G r0_6))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 564369380385 0 1 8 2 3 7 6 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_0 G r0_4))
                                · rcases e17 G with r1_9|b1_9
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 130373732815905 0 1 8 2 3 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_0 G r0_9))
                                    · rcases e52 G with r7_8|b7_8
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 10321964074785 0 1 8 7 6 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 632526692385 0 1 8 7 6 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                          · rcases e44 G with r5_8|b5_8
                                            · exact Or.inl (fast9 633378005025 0 1 8 5 4 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                            · exact Or.inr (fast10 111069870725665 0 1 5 8 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                      · rcases e58 G with r9_10|b9_10
                                        · rcases e35 G with r3_11|b3_11
                                          · rcases e8 G with r0_10|b0_10
                                            · exact Or.inl (fast9 10458253120545 0 1 8 2 3 4 5 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_9 r9_10 (r10_0 G r0_10))
                                            · rcases e20 G with r2_4|b2_4
                                              · rcases e29 G with r3_5|b3_5
                                                · rcases e5 G with r0_7|b0_7
                                                  · exact Or.inl (fast9 565064389665 0 1 8 2 3 4 5 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                                  · rcases e50 G with r6_10|b6_10
                                                    · exact Or.inl (fast9 9429181289505 0 1 8 2 3 7 6 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                                    · rcases e59 G with r9_11|b9_11
                                                      · rcases e46 G with r5_10|b5_10
                                                        · exact Or.inl (fast9 9427460969505 0 1 8 2 3 4 5 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                                        · rcases e54 G with r7_10|b7_10
                                                          · exact Or.inl (fast9 149067040576545 0 1 8 2 3 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                          · rcases e11 G with r1_3|b1_3
                                                            · rcases e30 G with r3_6|b3_6
                                                              · rcases e37 G with r4_7|b4_7
                                                                · exact Or.inl (fast9 654244722465 0 1 3 6 7 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                                · rcases e1 G with r0_3|b0_3
                                                                  · rcases e40 G with r4_10|b4_10
                                                                    · exact Or.inl (fast9 76519137752865 0 1 3 11 10 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                                    · rcases e18 G with r1_10|b1_10
                                                                      · exact Or.inl (fast9 3951375566625 0 1 10 3 5 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                                      · rcases e22 G with r2_6|b2_6
                                                                        · exact Or.inl (fast9 620744750625 0 1 3 5 4 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                                                        · exact Or.inr (fast10 94590366648865 0 1 5 4 11 10 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                                                  · rcases e22 G with r2_6|b2_6
                                                                    · exact Or.inl (fast9 620744750625 0 1 3 5 4 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                                                    · exact Or.inr (fast10 129743851923745 0 1 5 4 7 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                                              · exact Or.inr (fast10 94560016701985 0 1 5 4 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                                            · exact Or.inr (fast10 185819735667265 0 2 3 1 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                      · exact Or.inr (fast10 169906309169185 0 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                                · exact Or.inr (fast10 57197815962145 0 1 11 10 8 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 57197816515105 0 1 11 10 8 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 148461252024865 0 1 5 6 7 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 186398983585825 0 1 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 111276319178785 0 1 9 8 10 11 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                            · exact Or.inr (fast10 113284144732705 0 1 5 4 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 186334559076385 0 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 564369380385 0 1 8 2 3 7 6 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_0 G r0_4))
                        · exact Or.inr (fast10 130041027100705 0 1 5 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 7230443246625 0 1 8 2 3 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 75868034079265 0 1 5 11 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · rcases e27 G with r2_11|b2_11
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 113539876422945 0 1 8 9 2 11 10 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_0 G r0_7))
              · exact Or.inr (fast10 167570920701985 0 1 5 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
            · exact Or.inr (fast10 167568236349985 0 1 5 4 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
      · exact Or.inr (fast10 113903945124385 0 1 5 6 7 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
    · rcases e21 G with r2_5|b2_5
      · rcases e28 G with r3_4|b3_4
        · rcases e35 G with r3_11|b3_11
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 3951376549665 0 1 10 3 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 53429399799585 0 1 11 3 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e53 G with r7_9|b7_9
                · rcases e30 G with r3_6|b3_6
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 74150019866880 2 3 10 11 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 620744631585 0 1 4 5 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 57657345450240 2 3 11 10 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e32 G with r3_8|b3_8
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 652891997985 0 1 6 3 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 653646001185 0 1 7 2 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_5 (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 4988439056640 2 5 4 10 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_3 G r3_10) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e20 G with r2_4|b2_4
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 70959137706240 2 4 5 11 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_3 G r3_11) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                          · rcases e46 G with r5_10|b5_10
                                            · exact Or.inl (fast9 4988440039680 2 4 5 10 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_10 (r10_3 G r3_10) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                            · rcases e59 G with r9_11|b9_11
                                              · exact Or.inl (fast9 94835430355200 2 5 4 9 11 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_7 G) (r7_2 G r2_7))
                                              · rcases e5 G with r0_7|b0_7
                                                · exact Or.inl (fast9 653428868865 0 7 6 3 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
                                                · exact Or.inr (fast10 146744692375585 0 1 4 5 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 92373598669345 0 1 8 10 11 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 92360713411105 0 1 4 10 11 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 113284145715745 0 1 4 5 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · rcases e44 G with r5_8|b5_8
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 70959136723200 2 5 4 11 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                · exact Or.inr (fast10 92374419507745 0 1 8 10 11 4 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                              · exact Or.inr (fast10 129766401444385 0 1 4 5 8 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                        · exact Or.inr (fast10 113902620969505 0 1 4 5 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 74150019866880 2 3 10 11 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 3750924591360 2 3 10 6 7 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_2 G r2_8))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 74051150618880 2 3 10 11 9 7 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_2 G r2_8))
                            · exact Or.inr (fast10 109214441708065 0 1 10 8 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 113251177503265 0 1 5 4 7 11 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 111069870725665 0 1 5 8 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                · rcases e27 G with r2_11|b2_11
                  · rcases e2 G with r0_4|b0_4
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 111703512729345 0 4 5 3 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 289214536225 0 1 8 9 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57610419699745 0 1 11 10 8 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 167569561487905 0 1 5 6 7 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · rcases e49 G with r6_9|b6_9
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 6087699022080 2 5 4 3 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8))
              · exact Or.inr (fast10 148435767695905 0 1 5 4 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 148803507231265 0 1 5 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 92373590252065 0 1 8 10 11 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 92373599652385 0 1 8 10 11 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))

theorem b910_826 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r0_9 : G.red 0 9) (r3_10 : G.red 3 10) (r2_8 : G.red 2 8) (r3_7 : G.red 3 7) (b4_9 : G.blue 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e23 G with r2_7|b2_7
    · rcases e35 G with r3_11|b3_11
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 53148223817505 0 1 11 3 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
        · rcases e29 G with r3_5|b3_5
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 3670200567585 0 1 10 3 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 654450054945 0 1 4 5 3 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e32 G with r3_8|b3_8
                · rcases e42 G with r5_6|b5_6
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 6150430156545 0 6 5 4 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 88613802239745 0 6 5 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 436093470465 0 4 5 3 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e45 G with r5_9|b5_9
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 150929482479105 0 6 5 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167422156895745 0 6 5 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 654533736225 0 1 3 5 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 169327061250625 0 2 3 1 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 130041027100705 0 1 5 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                        · exact Or.inr (fast10 113903942175265 0 1 4 6 7 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 371668961025 0 4 5 3 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 113903945777185 0 1 5 6 7 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                · exact Or.inr (fast10 113285466921505 0 1 4 6 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 57608405228065 0 1 11 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 148803440384545 0 1 5 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 148805856266785 0 1 5 4 9 8 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_0 G b0_2))
  · exact Or.inr (fast10 148806024036385 0 1 5 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))

theorem b910_827 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (_r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r0_9 : G.red 0 9) (r3_10 : G.red 3 10) (r2_8 : G.red 2 8) (b3_7 : G.blue 3 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · rcases e38 G with r4_8|b4_8
    · rcases e45 G with r5_9|b5_9
      · rcases e17 G with r1_9|b1_9
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167284684649985 0 9 5 4 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e53 G with r7_9|b7_9
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 3942788842785 0 1 10 3 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 185818630468225 0 2 3 7 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186334559076385 0 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e20 G with r2_4|b2_4
          · rcases e35 G with r3_11|b3_11
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 73707636138240 2 3 10 11 6 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_2 G r2_8))
              · rcases e40 G with r4_10|b4_10
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 93011814082305 0 5 4 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 111276037046305 0 1 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 5723051694625 0 1 9 8 10 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 132668656410640 1 5 4 6 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
          · exact Or.inr (fast10 111276026563105 0 1 9 8 10 11 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_0 G b0_2))
      · exact Or.inr (fast10 130040875489825 0 1 5 9 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 129765997845025 0 1 5 4 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · rcases e45 G with r5_9|b5_9
    · rcases e38 G with r4_8|b4_8
      · rcases e18 G with r1_10|b1_10
        · exact Or.inl (fast9 3942788842785 0 1 10 3 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167284684649985 0 9 5 4 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
          · exact Or.inr (fast10 185818630468225 0 2 3 7 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 129765997845025 0 1 5 4 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 130040875489825 0 1 5 9 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))

theorem b910_828 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r4_11 : G.red 4 11) (r7_8 : G.red 7 8) (r6_10 : G.red 6 10) (r1_11 : G.red 1 11) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e1 G with r0_3|b0_3
  · rcases e44 G with r5_8|b5_8
    · exact Or.inl (fast9 52804212529185 0 1 11 4 5 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
    · rcases e15 G with r1_7|b1_7
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 53147804669985 0 1 11 4 9 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
        · rcases e35 G with r3_11|b3_11
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 141099077701665 0 1 7 8 9 5 4 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_0 G r0_3))
            · rcases e9 G with r0_11|b0_11
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 167423848227585 0 3 2 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 146235925696545 0 1 7 6 10 5 4 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_0 G r0_3))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 148868985557025 0 1 6 7 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 140738619217185 0 1 6 7 2 5 4 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_0 G r0_3))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 158330806363425 0 1 6 7 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 92390702487585 0 1 6 10 11 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 92386675955745 0 1 6 10 11 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 75868282263585 0 1 4 11 10 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 113820932741665 0 1 4 5 8 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e53 G with r7_9|b7_9
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 92386675955745 0 1 6 10 11 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                · exact Or.inr (fast10 74238516501025 0 1 10 11 8 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 3850274970145 0 1 10 5 4 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 363045755425 0 1 5 8 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 7176946227745 0 1 6 4 5 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · rcases e30 G with r3_6|b3_6
                · rcases e54 G with r7_10|b7_10
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 92359789811745 0 1 7 10 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 57206363953185 0 1 11 10 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 186195425650465 0 1 5 4 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186334559076385 0 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186180510810145 0 1 5 8 9 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186332948488225 0 1 5 4 6 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 148803440384545 0 1 5 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · rcases e49 G with r6_9|b6_9
    · rcases e54 G with r7_10|b7_10
      · rcases e29 G with r3_5|b3_5
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 88478846296320 2 3 5 4 11 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7))
          · exact Or.inr (fast10 113902620024865 0 1 5 4 6 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
        · rcases e5 G with r0_7|b0_7
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 53285919916065 0 1 11 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
            · rcases e27 G with r2_11|b2_11
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 53285914432545 0 1 11 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 167560750310160 1 3 2 7 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 167471348916480 2 3 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 148780188106785 0 1 4 5 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e15 G with r1_7|b1_7
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 148795753562145 0 1 7 8 9 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 88550153782305 0 1 7 2 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 123506995494945 0 1 7 8 9 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e31 G with r3_7|b3_7
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 53260151227425 0 1 11 2 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                        · rcases e16 G with r1_8|b1_8
                                          · exact Or.inl (fast9 123435486677025 0 1 8 9 5 4 11 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_2 G r2_11) r2_7 (r7_0 G r0_7))
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 150977569562880 2 3 7 6 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10))
                                            · rcases e59 G with r9_11|b9_11
                                              · rcases e9 G with r0_11|b0_11
                                                · rcases e24 G with r2_8|b2_8
                                                  · exact Or.inl (fast9 158764279268385 0 1 7 2 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                  · rcases e47 G with r5_11|b5_11
                                                    · rcases e10 G with r1_2|b1_2
                                                      · exact Or.inl (fast9 158812161983265 0 1 2 3 7 6 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                                                      · rcases e30 G with r3_6|b3_6
                                                        · exact Or.inl (fast9 158691357653025 0 1 7 8 9 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_0 G r0_11))
                                                        · rcases e37 G with r4_7|b4_7
                                                          · exact Or.inl (fast9 167539012534305 0 1 7 4 5 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_0 G r0_11))
                                                          · exact Or.inr (fast10 363053277985 0 1 2 8 9 3 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                                    · exact Or.inr (fast10 148730432599585 0 1 3 9 8 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 186113824602145 0 1 3 9 8 5 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 111566080586785 0 1 3 2 10 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 74150872154145 0 1 10 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 3317985352225 0 1 10 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 443799542305 0 1 4 6 7 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 95137887918625 0 1 4 6 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · rcases e31 G with r3_7|b3_7
                      · rcases e15 G with r1_7|b1_7
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 76384217268225 0 5 4 11 10 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 95147333256225 0 1 7 2 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 53148408383265 0 1 11 6 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_0 G r0_7))
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 123506995503360 2 3 7 8 9 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                                    · rcases e14 G with r1_6|b1_6
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 132240214720545 0 1 6 9 8 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                        · rcases e9 G with r0_11|b0_11
                                          · exact Or.inl (fast9 158627688118305 0 1 6 9 8 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
                                          · rcases e30 G with r3_6|b3_6
                                            · exact Or.inl (fast9 53294470812705 0 1 11 2 3 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 186332934909985 0 1 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                      · rcases e37 G with r4_7|b4_7
                                        · rcases e47 G with r5_11|b5_11
                                          · rcases e38 G with r4_8|b4_8
                                            · exact Or.inl (fast9 53285918933025 0 1 11 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                            · rcases e26 G with r2_10|b2_10
                                              · rcases e35 G with r3_11|b3_11
                                                · rcases e16 G with r1_8|b1_8
                                                  · exact Or.inl (fast9 6887332415265 0 1 8 9 6 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
                                                  · rcases e2 G with r0_4|b0_4
                                                    · exact Or.inl (fast9 129743186380065 0 1 7 3 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                                    · rcases e43 G with r5_7|b5_7
                                                      · rcases e28 G with r3_4|b3_4
                                                        · exact Or.inl (fast9 60475689948705 0 1 11 4 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                                        · rcases e12 G with r1_4|b1_4
                                                          · exact Or.inl (fast9 95660066145825 0 1 4 5 11 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                                          · rcases e59 G with r9_11|b9_11
                                                            · rcases e9 G with r0_11|b0_11
                                                              · rcases e10 G with r1_2|b1_2
                                                                · exact Or.inl (fast9 158837956952865 0 1 2 3 7 8 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_0 G r0_11))
                                                                · rcases e57 G with r8_11|b8_11
                                                                  · rcases e20 G with r2_4|b2_4
                                                                    · exact Or.inl (fast9 163828113802785 0 1 7 6 10 2 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) r2_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                                                                    · rcases e39 G with r4_9|b4_9
                                                                      · exact Or.inl (fast9 167539011551265 0 1 7 5 4 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_0 G r0_11))
                                                                      · rcases e8 G with r0_10|b0_10
                                                                        · exact Or.inl (fast9 115449531758625 0 1 7 4 5 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                                                                        · exact Or.inr (fast10 11583582664225 0 1 6 4 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                                                  · rcases e8 G with r0_10|b0_10
                                                                    · exact Or.inl (fast9 115449531758625 0 1 7 4 5 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                                                                    · exact Or.inr (fast10 169840193389345 0 1 2 3 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                                              · exact Or.inr (fast10 186332867675425 0 1 4 3 2 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                                            · exact Or.inr (fast10 130313612833825 0 1 3 2 8 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                                      · exact Or.inr (fast10 436098184225 0 1 3 2 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 150676098545185 0 1 6 4 5 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 9238530533665 0 1 6 4 5 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 113284113279265 0 1 6 4 5 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 662555690785 0 1 6 7 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 435816051745 0 1 3 2 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 130038870126625 0 1 3 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 57619486083105 0 1 11 10 6 9 8 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_0 G r0_7))
                        · exact Or.inr (fast10 589575895585 0 1 3 7 6 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 76384215171105 0 1 4 11 10 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                · exact Or.inr (fast10 167568153467425 0 1 4 5 3 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · rcases e46 G with r5_10|b5_10
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 165142909681680 1 8 9 6 7 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_1 G r1_11))
              · exact Or.inr (fast10 299195970145 0 2 3 9 8 1 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 6896265736705 0 2 3 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 8351114371105 0 1 5 4 6 7 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
    · rcases e34 G with r3_10|b3_10
      · rcases e27 G with r2_11|b2_11
        · rcases e47 G with r5_11|b5_11
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast9 162136425242880 2 3 10 6 7 8 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_2 G r2_11))
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 162136433107200 2 3 10 6 7 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_2 G r2_11))
              · rcases e15 G with r1_7|b1_7
                · rcases e9 G with r0_11|b0_11
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 129743187366945 0 1 7 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 167487350011425 0 1 7 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 129743186383905 0 1 7 2 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e51 G with r6_11|b6_11
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 109506365244705 0 1 10 3 2 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 167350447928865 0 1 9 8 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 163828105504545 0 1 7 6 10 3 2 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) r2_4 r4_11 (r11_0 G r0_11))
                                    · rcases e35 G with r3_11|b3_11
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 163828113372705 0 1 7 6 10 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_5 r5_11 (r11_0 G r0_11))
                                          · rcases e28 G with r3_4|b3_4
                                            · exact Or.inl (fast9 163828105508385 0 1 7 6 10 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_4 r4_11 (r11_0 G r0_11))
                                            · rcases e43 G with r5_7|b5_7
                                              · exact Or.inl (fast9 161629827777825 0 1 10 3 2 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                                              · rcases e16 G with r1_8|b1_8
                                                · exact Or.inl (fast9 164940786730785 0 1 8 7 6 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                · exact Or.inr (fast10 290323916065 0 1 8 9 2 3 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 9238561990945 0 1 5 4 6 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 132667248239905 0 1 5 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 113902619986465 0 1 5 4 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 158330554701345 0 1 7 6 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 3659421690145 0 1 10 8 9 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 3659457459745 0 1 10 8 9 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 8351114332705 0 1 5 4 6 7 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 148434985178145 0 1 7 2 3 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 148434976330785 0 1 7 2 3 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 111053166293520 1 2 3 6 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_1 G r1_7))
                            · exact Or.inr (fast10 186334022336545 0 1 5 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186332866814785 0 3 2 1 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186332948488225 0 1 5 4 6 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e46 G with r5_10|b5_10
                  · rcases e24 G with r2_8|b2_8
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 59414553043200 2 3 11 4 5 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_2 G r2_8))
                      · exact Or.inr (fast10 167568236388385 0 1 5 4 6 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                    · exact Or.inr (fast10 516275153185 0 1 7 6 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 8350295498785 0 1 7 6 4 5 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
          · rcases e5 G with r0_7|b0_7
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 78067875931425 0 1 4 11 2 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
              · exact Or.inr (fast10 95137825004065 0 1 4 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 111276855926785 0 3 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 167568236349985 0 1 5 4 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
      · exact Or.inr (fast10 9238561987105 0 1 5 4 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))

theorem b910_829 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r4_11 : G.red 4 11) (r7_8 : G.red 7 8) (r6_10 : G.red 6 10) (r1_11 : G.red 1 11) (b2_7 : G.blue 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · rcases e18 G with r1_10|b1_10
    · rcases e47 G with r5_11|b5_11
      · rcases e45 G with r5_9|b5_9
        · exact Or.inl (fast9 109441478295585 0 1 10 6 7 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
        · rcases e35 G with r3_11|b3_11
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast9 109441471414305 0 1 10 6 7 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 160963613460240 1 10 6 7 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_1 G r1_11))
              · rcases e51 G with r6_11|b6_11
                · rcases e1 G with r0_3|b0_3
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 108853060933665 0 1 10 6 7 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 108853067814945 0 1 10 6 7 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 108891715172385 0 1 10 6 7 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_0 G r0_8))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 108891723005985 0 1 10 6 7 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_0 G r0_8))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 108891723989025 0 1 10 6 7 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_0 G r0_8))
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 127033657024545 0 1 10 6 7 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 130313606175265 0 1 5 4 8 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 590108457505 0 1 5 4 6 7 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                        · exact Or.inr (fast10 8351114332705 0 1 5 4 6 7 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 108891715172385 0 1 10 6 7 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_0 G r0_8))
                    · exact Or.inr (fast10 654532978465 0 1 5 4 6 7 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                · exact Or.inr (fast10 113902619986465 0 1 5 4 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
          · exact Or.inr (fast10 57611239563520 2 3 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
      · exact Or.inr (fast10 111276855927040 2 3 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
    · exact Or.inr (fast10 11584938407440 1 5 4 6 7 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_1 G b1_10))
  · exact Or.inr (fast10 663122904865 0 1 5 4 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_830 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b1_5 : G.blue 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (r4_11 : G.red 4 11) (r7_8 : G.red 7 8) (r6_10 : G.red 6 10) (b1_11 : G.blue 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e3 G with r0_5|b0_5
  · rcases e22 G with r2_6|b2_6
    · rcases e31 G with r3_7|b3_7
      · rcases e53 G with r7_9|b7_9
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 131959537148160 2 3 7 8 5 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
          · rcases e15 G with r1_7|b1_7
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 132303129288960 2 3 7 8 9 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
              · exact Or.inr (fast10 57745842084385 0 1 11 10 8 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · rcases e26 G with r2_10|b2_10
          · rcases e47 G with r5_11|b5_11
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 123147006784545 0 1 3 2 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
              · rcases e20 G with r2_4|b2_4
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 129756423594240 2 3 8 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                  · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 57610410199585 0 1 11 10 8 9 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_0 G b0_2))
            · exact Or.inr (fast10 53328298220065 0 1 11 5 4 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 10412698634785 0 1 5 4 6 7 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_0 G b0_2))
      · exact Or.inr (fast10 186334272774160 1 5 4 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
    · exact Or.inr (fast10 186332930598160 1 5 4 6 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
  · rcases e31 G with r3_7|b3_7
    · rcases e22 G with r2_6|b2_6
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 132303129288960 2 3 7 8 9 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 131959537148160 2 3 7 8 5 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
          · exact Or.inr (fast10 57745842084385 0 1 11 10 8 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 186332930598160 1 5 4 6 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
    · exact Or.inr (fast10 186334272774160 1 5 4 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
end WildCycles.Offset
