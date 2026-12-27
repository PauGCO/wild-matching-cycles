import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_602 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r3_6 : G.red 3 6) (r2_5 : G.red 2 5) (r0_6 : G.red 0 6) (b1_10 : G.blue 1 10) (r5_7 : G.red 5 7) (b9_10 : G.blue 9 10) (b3_8 : G.blue 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · rcases e14 G with r1_6|b1_6
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 150633148872225 0 1 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e37 G with r4_7|b4_7
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 53139325067520 2 3 11 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 52778863379745 0 1 11 3 2 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e50 G with r6_10|b6_10
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 57617080131840 2 3 11 10 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                · rcases e45 G with r5_9|b5_9
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 92947444949025 0 1 6 10 11 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 132229314404385 0 1 8 9 5 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 57763106791680 2 3 11 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 94558127407905 0 1 2 3 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 111050734467105 0 1 6 4 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
                                  · rcases e31 G with r3_7|b3_7
                                    · exact Or.inl (fast9 92360916099105 0 1 6 10 11 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 129967858227745 0 1 9 8 4 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 92601222994465 0 1 9 10 11 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 57589429182720 2 3 11 10 6 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_2 G r2_7))
                              · exact Or.inr (fast10 73702992082465 0 1 10 11 7 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 169550400520225 0 1 9 8 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 57552568556065 0 1 11 10 9 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 59890181642785 0 1 11 7 6 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · rcases e44 G with r5_8|b5_8
          · rcases e20 G with r2_4|b2_4
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 52778864362785 0 1 11 3 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e3 G with r0_5|b0_5
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 111051807946785 0 1 6 7 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 515456255265 0 1 6 3 2 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                    · exact Or.inr (fast10 74184017746465 0 1 10 11 7 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 130105307902465 0 2 3 8 9 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 169550276941345 0 1 9 8 3 2 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_7 b7_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 73702988749345 0 1 10 11 7 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 95074520177185 0 1 6 7 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 113491625155105 0 1 9 6 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_603 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r3_6 : G.red 3 6) (r2_5 : G.red 2 5) (r0_6 : G.red 0 6) (b1_10 : G.blue 1 10) (b5_7 : G.blue 5 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · rcases e16 G with r1_8|b1_8
    · exact Or.inl (fast9 287920457505 0 1 8 9 4 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_0 G r0_6))
    · rcases e49 G with r6_9|b6_9
      · rcases e20 G with r2_4|b2_4
        · rcases e54 G with r7_10|b7_10
          · exact Or.inl (fast9 57657093792000 2 3 11 10 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 53326471709985 0 1 11 3 2 5 4 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_0 G r0_6))
            · rcases e38 G with r4_8|b4_8
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150839290525185 0 6 9 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e28 G with r3_4|b3_4
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 579975140385 0 1 5 2 3 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 579977233185 0 1 2 3 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 158553052907265 0 6 9 8 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 57617080131840 2 3 11 10 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                              · rcases e31 G with r3_7|b3_7
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 579975996705 0 1 4 5 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                  · rcases e33 G with r3_9|b3_9
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 579977229345 0 1 3 2 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 185819484992065 0 2 3 1 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 183990359180065 0 1 2 3 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 92938950631680 2 5 4 10 11 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                                  · exact Or.inr (fast10 5723051694625 0 1 9 8 10 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e45 G with r5_9|b5_9
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167486584991745 0 6 3 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_3 G r3_6) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 579977229345 0 1 3 2 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 57690111156480 2 3 11 10 4 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                                      · exact Or.inr (fast10 185853526684705 0 1 3 2 6 7 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 185819733317185 0 4 5 1 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 130041026447905 0 1 5 9 8 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                            · exact Or.inr (fast10 5723202652705 0 1 9 8 10 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 130103302652160 2 5 4 8 9 10 11 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_2 G r2_6))
                          · exact Or.inr (fast10 169550393923105 0 1 9 8 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 95074472991265 0 1 5 7 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 92373480151585 0 1 8 10 11 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · rcases e32 G with r3_8|b3_8
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 151002529624320 2 5 4 6 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_2 G r2_10))
                  · exact Or.inr (fast10 150858316974625 0 1 9 8 4 5 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (fast10 73702987766305 0 1 10 11 7 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 111275900733985 0 1 9 8 10 11 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
      · rcases e32 G with r3_8|b3_8
        · rcases e2 G with r0_4|b0_4
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 113251999437825 0 4 5 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
            · rcases e28 G with r3_4|b3_4
              · rcases e34 G with r3_10|b3_10
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57174763525665 0 1 11 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                  · rcases e31 G with r3_7|b3_7
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 94783636926465 0 4 9 8 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 506960827425 0 1 5 2 3 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 111052976190465 0 4 5 2 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 151076635413025 0 1 5 7 6 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                        · exact Or.inr (fast10 111275900733985 0 1 9 8 10 11 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57610661304865 0 1 11 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 132230852680225 0 1 8 9 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 289465211425 0 1 8 9 6 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · rcases e26 G with r2_10|b2_10
            · rcases e47 G with r5_11|b5_11
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 53219095314465 0 1 11 5 4 9 8 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_0 G r0_6))
                · exact Or.inr (fast10 57610671357985 0 1 11 10 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 144398790295585 0 1 10 8 9 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
            · rcases e57 G with r8_11|b8_11
              · rcases e11 G with r1_3|b1_3
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 506962916385 0 1 3 2 5 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                  · exact Or.inr (fast10 113491635208225 0 1 9 6 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 436066726465 0 2 3 1 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 74103345774625 0 1 10 11 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 113491625155105 0 1 9 6 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · rcases e24 G with r2_8|b2_8
    · rcases e33 G with r3_9|b3_9
      · rcases e31 G with r3_7|b3_7
        · rcases e34 G with r3_10|b3_10
          · rcases e22 G with r2_6|b2_6
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57174763525665 0 1 11 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 130330852020480 2 5 4 6 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                · rcases e20 G with r2_4|b2_4
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 15190029345 0 1 8 2 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 113839232405760 2 4 6 7 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 436093350945 0 1 5 2 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 436090401825 0 1 4 2 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 70813679243520 2 4 5 11 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7))
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e28 G with r3_4|b3_4
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 653680538625 0 6 7 2 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 111639154356480 2 5 4 6 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_2 G r2_8))
                                        · exact Or.inr (fast10 97484605161505 0 1 4 5 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 76373112166945 0 1 5 11 10 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 106069858949665 0 1 4 5 7 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 436093481985 0 4 5 2 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 76100505567265 0 1 9 11 10 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 57610821110305 0 1 11 10 8 9 4 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_0 G b0_2))
                  · exact Or.inr (fast10 111275900733985 0 1 9 8 10 11 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
            · exact Or.inr (fast10 3661618350625 0 1 10 8 9 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
          · exact Or.inr (fast10 132149169920545 0 1 9 4 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 3661467392545 0 1 10 8 9 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 74218383841825 0 1 10 11 7 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 74257038510625 0 1 10 11 7 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))

theorem b910_604 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r3_6 : G.red 3 6) (r2_5 : G.red 2 5) (b0_6 : G.blue 0 6) (r1_3 : G.red 1 3) (r5_8 : G.red 5 8) (b9_10 : G.blue 9 10) (r2_4 : G.red 2 4) (b0_9 : G.blue 0 9) (b7_10 : G.blue 7 10) (r5_11 : G.red 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · exact Or.inl (fast9 53212367888640 2 3 11 5 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
  · rcases e5 G with r0_7|b0_7
    · rcases e18 G with r1_10|b1_10
      · exact Or.inl (fast9 73669829678625 0 1 10 11 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
      · rcases e32 G with r3_8|b3_8
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 150633687958785 0 7 6 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 52779115037985 0 1 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 28325655585 0 1 3 2 5 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 19733632545 0 1 5 8 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                · exact Or.inr (fast10 148870448545825 0 1 5 4 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 148797430706785 0 2 3 8 9 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · rcases e43 G with r5_7|b5_7
      · rcases e8 G with r0_10|b0_10
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 150633902863905 0 1 7 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 150633151087905 0 1 6 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 150634540511265 0 1 3 5 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 150634795118625 0 1 3 4 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (fast10 130087094098465 0 1 6 7 9 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 40643146785 0 1 3 2 4 6 7 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_0 G r0_8))
          · rcases e38 G with r4_8|b4_8
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 106069642256640 2 3 6 7 5 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
              · rcases e46 G with r5_10|b5_10
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 53293401841920 2 3 11 5 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 95210892960000 2 3 6 4 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_2 G r2_9))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158331662840865 0 1 3 2 4 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 148435485929505 0 1 3 6 7 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 131964004081920 2 3 6 7 8 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 151003303710720 3 6 7 5 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_3 G r3_10))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 95146468450560 2 3 6 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8))
                                    · exact Or.inr (fast10 186050802648865 0 1 9 6 7 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 94560306078480 1 3 2 4 11 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) (r6_1 G r1_6))
                                  · exact Or.inr (fast10 95138954739745 0 1 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 186232052396545 0 2 3 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 148668581696545 0 1 9 2 3 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · rcases e13 G with r1_5|b1_5
                      · rcases e45 G with r5_9|b5_9
                        · rcases e3 G with r0_5|b0_5
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 35242071585 0 1 7 6 3 2 4 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 r4_8 (r8_5 G r5_8) (r5_0 G r0_5))
                            · rcases e42 G with r5_6|b5_6
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 36349228065 0 1 3 2 4 6 7 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_0 G r0_5))
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e34 G with r3_10|b3_10
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167125875766305 0 1 3 2 4 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_5 G r5_6) r5_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 52778832905505 0 1 11 3 2 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 298627510305 0 1 3 9 8 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 57747563387425 0 1 11 10 8 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 579914318625 0 1 2 3 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 146744436343585 0 1 2 3 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 130086842440225 0 1 7 6 9 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 134729707159585 0 1 7 6 5 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 580988052240 1 3 2 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                            · exact Or.inr (fast10 148804320428545 0 2 7 6 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e16 G with r1_8|b1_8
                            · rcases e14 G with r1_6|b1_6
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 158331662840865 0 1 3 2 4 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 94597501435920 1 6 7 3 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_1 G r1_8))
                                  · exact Or.inr (fast10 113458008136225 0 1 9 5 4 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 151020770885665 0 1 6 7 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                            · exact Or.inr (fast10 132231747469345 0 1 8 9 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 129949940357665 0 1 9 6 7 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 99546188480545 0 1 5 4 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · rcases e28 G with r3_4|b3_4
                  · rcases e12 G with r1_4|b1_4
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 150634795115280 1 3 2 4 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_1 G r1_10))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 92938854539520 2 3 6 10 11 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 158331662840865 0 1 3 2 4 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 371673277200 1 3 2 4 9 8 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_1 G r1_6))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 150849543475200 3 8 9 4 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_3 G r3_10))
                                  · exact Or.inr (fast10 97200528988705 0 1 6 7 11 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 109368456550945 0 1 10 6 7 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · rcases e33 G with r3_9|b3_9
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 371673154320 1 4 2 3 9 8 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_1 G r1_6))
                            · exact Or.inr (fast10 95220556890145 0 1 6 7 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 148711537979905 0 2 3 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 146744440717345 0 1 4 5 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 94765240064545 0 1 9 7 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · rcases e42 G with r5_6|b5_6
              · rcases e46 G with r5_10|b5_10
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167125875766305 0 1 3 2 4 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_5 G r5_6) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 75868322476065 0 1 3 11 10 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 53074931032320 2 3 11 9 8 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                        · rcases e13 G with r1_5|b1_5
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 131941455389985 0 1 6 4 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 57176908769040 1 3 11 10 5 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) (r6_1 G r1_6))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e33 G with r3_9|b3_9
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 3299982415905 0 1 10 5 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 148797432987745 0 5 4 8 9 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 186180392150785 0 5 4 8 9 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 111567155307265 0 3 2 7 10 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 186042951231265 0 1 9 8 4 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 148870448545825 0 1 5 4 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e33 G with r3_9|b3_9
                        · rcases e27 G with r2_11|b2_11
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 36349228065 0 1 3 2 4 6 7 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_0 G r0_5))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 73667406488865 0 1 10 11 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 87963204989985 0 1 3 2 11 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e45 G with r5_9|b5_9
                                    · rcases e34 G with r3_10|b3_10
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 131942277207585 0 1 7 6 3 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 92359104149025 0 1 3 10 11 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 113475334769185 0 1 9 8 4 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 131963994675745 0 1 6 7 8 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_4 G b4_8) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 186389827551265 0 1 6 7 8 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 129764971551265 0 1 6 7 8 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e32 G with r3_8|b3_8
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 88250713186560 2 3 8 9 11 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                                · rcases e31 G with r3_7|b3_7
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 75881207374080 2 3 8 11 10 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                                    · rcases e34 G with r3_10|b3_10
                                      · rcases e45 G with r5_9|b5_9
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 36349228065 0 1 3 2 4 6 7 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_0 G r0_5))
                                          · rcases e1 G with r0_3|b0_3
                                            · rcases e15 G with r1_7|b1_7
                                              · exact Or.inl (fast9 35241948705 0 1 7 6 4 2 3 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_0 G r0_5))
                                              · rcases e16 G with r1_8|b1_8
                                                · exact Or.inl (fast9 15159674145 0 1 8 3 2 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                                · rcases e13 G with r1_5|b1_5
                                                  · rcases e19 G with r1_11|b1_11
                                                    · exact Or.inl (fast9 52778832905505 0 1 11 3 2 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                                    · rcases e18 G with r1_10|b1_10
                                                      · exact Or.inl (fast9 3300809655585 0 1 10 3 2 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                                      · rcases e40 G with r4_10|b4_10
                                                        · exact Or.inl (fast9 148435237220385 0 1 3 7 6 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                                        · exact Or.inr (fast10 167496259144225 0 1 6 7 9 8 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 167561441577505 0 1 5 4 8 9 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 148868985563425 0 1 6 7 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 186196553039905 0 1 6 7 9 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 183988933134625 0 1 6 7 9 8 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 134729953203745 0 1 6 7 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 169695281969185 0 1 6 7 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 176292352198945 0 1 6 7 9 8 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 95138944686625 0 1 6 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 95074531213345 0 1 6 7 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 148659998359585 0 1 9 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 169550400520225 0 1 9 8 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e28 G with r3_4|b3_4
        · rcases e40 G with r4_10|b4_10
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 94560554787600 1 3 2 5 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_1 G r1_7))
            · rcases e33 G with r3_9|b3_9
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 131964001132800 2 3 6 7 8 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4))
                · rcases e12 G with r1_4|b1_4
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 129781035512865 0 1 3 2 4 10 11 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_0 G r0_8))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151002467745825 0 1 4 3 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 92874483114240 2 3 4 10 11 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 158626168123425 0 1 3 9 8 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 111704104243200 3 7 6 4 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_3 G r3_9))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 148657564688400 1 3 9 8 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_1 G r1_6))
                                · exact Or.inr (fast10 130040922675745 0 1 6 9 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 111704104243200 3 7 6 4 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_3 G r3_9))
                          · exact Or.inr (fast10 111276277668385 0 1 9 8 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 92874483114240 2 3 4 10 11 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                      · exact Or.inr (fast10 113904047030305 0 1 4 5 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                    · exact Or.inr (fast10 132668692037665 0 1 4 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e41 G with r4_11|b4_11
                · rcases e2 G with r0_4|b0_4
                  · rcases e51 G with r6_11|b6_11
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 27788915745 0 1 3 2 5 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 506946204705 0 1 3 2 5 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 123146754143265 0 1 3 2 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 129781035512865 0 1 3 2 4 10 11 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_0 G r0_8))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 129742512141345 0 1 3 2 5 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 53356385617185 0 1 11 3 2 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 76416870226465 0 1 7 11 10 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 57747563387425 0 1 11 10 8 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 95138693028385 0 1 7 6 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 130040882409985 0 2 3 9 8 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 113800263342625 0 1 7 5 4 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e57 G with r8_11|b8_11
            · rcases e33 G with r3_9|b3_9
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 88186825416720 1 3 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7))
                · rcases e31 G with r3_7|b3_7
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 150664036819200 2 3 7 6 4 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_2 G r2_10))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150663164408865 0 1 3 2 4 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 150663262970640 1 3 2 5 4 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_8 r8_11 (r11_10 G) (r10_1 G r1_10))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 111081620578560 2 3 7 6 10 11 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 158364157228065 0 1 3 2 5 4 6 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_8 r8_11 (r11_0 G r0_11))
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 141180752175360 2 3 7 6 4 9 8 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_2 G r2_5))
                                    · rcases e34 G with r3_10|b3_10
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 94577481642240 2 4 5 8 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_2 G r2_6))
                                        · exact Or.inr (fast10 186025357084705 0 1 9 4 5 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 9239284521505 0 1 7 5 4 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 7323729102625 0 1 7 5 4 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 111276605243425 0 1 9 8 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 10120645315105 0 1 9 8 6 7 5 4 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_0 G b0_2))
                  · exact Or.inr (fast10 5723051694625 0 1 9 8 10 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 6896015061505 0 2 3 9 8 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 94783930826785 0 1 9 8 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 5722514954785 0 1 9 8 10 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_605 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r3_6 : G.red 3 6) (r2_5 : G.red 2 5) (b0_6 : G.blue 0 6) (r1_3 : G.red 1 3) (r5_8 : G.red 5 8) (_b9_10 : G.blue 9 10) (_r2_4 : G.red 2 4) (b0_9 : G.blue 0 9) (b7_10 : G.blue 7 10) (b5_11 : G.blue 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · rcases e37 G with r4_7|b4_7
    · rcases e6 G with r0_8|b0_8
      · rcases e50 G with r6_10|b6_10
        · exact Or.inl (fast9 75905066545185 0 1 3 11 10 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 39820945185 0 1 4 7 6 3 2 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_8 (r8_0 G r0_8))
          · exact Or.inr (fast10 97484605161505 0 1 4 5 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · rcases e12 G with r1_4|b1_4
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 509227840545 0 1 3 2 5 8 9 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_7 (r7_0 G r0_7))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 57690094444800 2 3 11 10 6 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
            · rcases e28 G with r3_4|b3_4
              · rcases e2 G with r0_4|b0_4
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 508959470625 0 1 3 2 5 8 9 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_0 G r0_4))
                  · rcases e13 G with r1_5|b1_5
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150929452265505 0 1 4 9 8 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 506946204705 0 1 3 2 5 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 27788915745 0 1 3 2 5 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 73701646751265 0 1 10 11 3 2 5 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_8 (r8_4 G r4_8) (r4_0 G r0_4))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 132375191826465 0 1 3 5 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                  · rcases e32 G with r3_8|b3_8
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167151542940705 0 1 3 2 5 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e33 G with r3_9|b3_9
                                        · exact Or.inl (fast9 363045937185 0 1 5 8 9 3 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 516815204880 1 2 3 6 7 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5))
                                          · exact Or.inr (fast10 186197401944865 0 1 2 3 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 113491625155105 0 1 9 6 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 146460976218145 0 1 9 8 10 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 129992646787105 0 1 9 7 6 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_0 G b0_8))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e40 G with r4_10|b4_10
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 132375191826465 0 1 3 5 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 506946204705 0 1 3 2 5 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 10402416571425 0 1 3 2 5 8 9 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_0 G r0_10))
                                  · rcases e33 G with r3_9|b3_9
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 580632790305 0 1 7 3 2 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                      · rcases e41 G with r4_11|b4_11
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 148730429386785 0 1 3 9 8 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 31231391265 0 1 3 7 6 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                            · exact Or.inr (fast10 92949118454305 0 1 5 10 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 99546188480545 0 1 5 4 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 76418041027105 0 1 5 11 10 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 167562364321825 0 1 5 4 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                            · exact Or.inr (fast10 76375259126305 0 1 5 11 10 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 146460976218145 0 1 9 8 10 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 76375410084385 0 1 5 11 10 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                · exact Or.inr (fast10 146460374597665 0 1 9 8 10 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 93021247307905 0 6 7 10 11 5 4 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_1 G b1_4) b1_9 (b9_8 G) (b8_0 G b0_8))
    · exact Or.inr (fast10 111276604260385 0 1 9 8 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
  · rcases e16 G with r1_8|b1_8
    · rcases e52 G with r7_8|b7_8
      · rcases e22 G with r2_6|b2_6
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 57206974521600 2 3 11 10 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
          · exact Or.inr (fast10 146460976218145 0 1 9 8 10 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 113458160077345 0 1 9 4 5 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
      · exact Or.inr (fast10 113492805025825 0 1 9 4 5 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 132231748452385 0 1 8 9 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))

theorem b910_606 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (_r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r3_6 : G.red 3 6) (r2_5 : G.red 2 5) (b0_6 : G.blue 0 6) (r1_3 : G.red 1 3) (r5_8 : G.red 5 8) (_b9_10 : G.blue 9 10) (b2_4 : G.blue 2 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e43 G with r5_7|b5_7
  · rcases e45 G with r5_9|b5_9
    · rcases e32 G with r3_8|b3_8
      · rcases e54 G with r7_10|b7_10
        · exact Or.inl (fast9 167342500024320 3 8 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11))
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 167341963284480 3 8 9 5 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_3 G r3_11))
          · rcases e24 G with r2_8|b2_8
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 652908771105 0 1 3 6 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 24031736865 0 1 3 2 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 23494997025 0 1 3 2 8 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e31 G with r3_7|b3_7
                    · rcases e47 G with r5_11|b5_11
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 150642848313600 2 8 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 151066892055585 0 1 3 2 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 150650364502800 1 3 2 8 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 158351258760225 0 1 3 2 8 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                · rcases e42 G with r5_6|b5_6
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 39820081185 0 1 3 7 6 4 5 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_0 G r0_8))
                                    · rcases e33 G with r3_9|b3_9
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 111639964688640 2 3 7 6 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_2 G r2_8))
                                        · rcases e34 G with r3_10|b3_10
                                          · rcases e41 G with r4_11|b4_11
                                            · exact Or.inl (fast9 106142406877440 2 3 7 6 4 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_2 G r2_8))
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 95146448482560 2 6 4 5 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_2 G r2_8))
                                              · exact Or.inr (fast10 111276848515105 0 1 9 8 10 11 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_0 G b0_7))
                                          · rcases e3 G with r0_5|b0_5
                                            · rcases e38 G with r4_8|b4_8
                                              · exact Or.inl (fast9 23749604385 0 1 3 2 8 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                              · exact Or.inr (fast10 9022267029025 0 1 9 8 4 2 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 53366952894720 2 3 11 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                              · exact Or.inr (fast10 6804396931105 0 1 9 7 6 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 148642812282145 0 1 9 3 2 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 5723740636705 0 1 9 8 10 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 132166428789025 0 1 9 8 6 7 11 10 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_0 G b0_4))
                      · exact Or.inr (fast10 146460976218145 0 1 9 8 10 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 5723480557345 0 1 9 8 10 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 148659992134945 0 1 9 8 2 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
      · rcases e12 G with r1_4|b1_4
        · rcases e3 G with r0_5|b0_5
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 75868040343585 0 1 3 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 75868577083425 0 1 3 11 10 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
              · exact Or.inr (fast10 9022015493665 0 1 9 8 3 2 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 148462425560065 0 5 4 2 3 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 148462423462945 0 1 4 2 3 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 148806025019905 0 2 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
  · exact Or.inr (fast10 111275900733985 0 1 9 8 10 11 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))

theorem b910_607 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r3_6 : G.red 3 6) (r2_5 : G.red 2 5) (b0_6 : G.blue 0 6) (r1_3 : G.red 1 3) (b5_8 : G.blue 5 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e40 G with r4_10|b4_10
  · rcases e39 G with r4_9|b4_9
    · rcases e6 G with r0_8|b0_8
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 40925279265 0 1 3 2 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 589004489985 0 7 6 3 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e34 G with r3_10|b3_10
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 589289705505 0 1 7 6 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 53364975420705 0 1 11 3 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 588533609505 0 1 3 2 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 7185486001185 0 1 3 2 5 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 95146410980385 0 1 3 2 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 167496014367265 0 1 7 6 9 8 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                      · exact Or.inr (fast10 370247506465 0 1 7 6 9 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 588484392225 0 1 3 6 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_2 G r2_6) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (fast10 113474545944865 0 1 9 8 7 11 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_0 G b0_6))
      · rcases e52 G with r7_8|b7_8
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 517817644065 0 1 3 2 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 8131507134720 2 3 6 7 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
            · rcases e12 G with r1_4|b1_4
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 654819274785 0 1 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 581519876880 1 3 2 5 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_1 G r1_4))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 167560683659520 2 3 6 7 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_2 G r2_11))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e20 G with r2_4|b2_4
                        · rcases e1 G with r0_3|b0_3
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 148732033339425 0 1 4 9 8 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                            · exact Or.inr (fast10 167351090678305 0 1 9 8 5 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                          · exact Or.inr (fast10 140962811652385 0 1 9 8 5 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 140963415983905 0 1 9 8 5 4 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 158555702720545 0 1 9 8 5 4 3 2 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_0 G b0_7))
              · exact Or.inr (fast10 148870449528865 0 1 4 5 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · rcases e46 G with r5_10|b5_10
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 6599625618465 0 1 3 2 5 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e41 G with r4_11|b4_11
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 111053229204240 1 3 2 5 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_1 G r1_7))
                · rcases e28 G with r3_4|b3_4
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 132286126629120 2 3 6 7 9 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 132302232756480 2 3 6 8 9 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 111630499786785 0 1 3 5 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 111639089586960 1 3 2 5 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_1 G r1_8))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 148435485929505 0 1 3 6 7 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 6599088878625 0 1 3 2 5 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                    · rcases e32 G with r3_8|b3_8
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 130360853148705 0 1 3 2 5 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_0 G r0_9))
                                        · rcases e23 G with r2_7|b2_7
                                          · exact Or.inl (fast9 131942805222945 0 1 3 6 7 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 111050750506785 0 1 3 6 10 11 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_4 G) (r4_0 G r0_4))
                                            · rcases e20 G with r2_4|b2_4
                                              · rcases e31 G with r3_7|b3_7
                                                · rcases e12 G with r1_4|b1_4
                                                  · rcases e14 G with r1_6|b1_6
                                                    · exact Or.inl (fast9 148434126980385 0 1 6 3 2 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                                    · rcases e33 G with r3_9|b3_9
                                                      · rcases e37 G with r4_7|b4_7
                                                        · rcases e49 G with r6_9|b6_9
                                                          · exact Or.inl (fast9 167470244962560 2 3 7 6 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
                                                          · rcases e1 G with r0_3|b0_3
                                                            · rcases e24 G with r2_8|b2_8
                                                              · exact Or.inl (fast9 113266886522145 0 1 3 8 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_2 G r2_8) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                                              · rcases e38 G with r4_8|b4_8
                                                                · rcases e51 G with r6_11|b6_11
                                                                  · exact Or.inl (fast9 129742512141345 0 1 3 2 5 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                                                                  · rcases e58 G with r9_10|b9_10
                                                                    · exact Or.inl (fast9 7112471688225 0 1 3 2 5 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                                                    · rcases e13 G with r1_5|b1_5
                                                                      · exact Or.inl (fast9 92359114716705 0 1 5 10 11 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_0 G r0_4))
                                                                      · exact Or.inr (fast10 113839268956705 0 1 5 7 6 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                                                · exact Or.inr (fast10 93086495014945 0 1 6 10 11 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                                            · exact Or.inr (fast10 130040922679585 0 1 6 9 8 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                                        · exact Or.inr (fast10 93086495997985 0 1 6 10 11 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 111631619103265 0 1 6 7 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 149161366454305 0 1 4 5 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 129967941786145 0 1 9 8 6 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 111081620572705 0 1 7 6 10 11 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 129742512141345 0 1 3 2 5 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 113491373496865 0 1 9 7 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e31 G with r3_7|b3_7
                                      · rcases e50 G with r6_10|b6_10
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 148434126980385 0 1 6 3 2 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                          · rcases e33 G with r3_9|b3_9
                                            · rcases e24 G with r2_8|b2_8
                                              · exact Or.inl (fast9 6086847832320 2 3 7 6 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8))
                                              · rcases e37 G with r4_7|b4_7
                                                · exact Or.inl (fast9 6599340536865 0 1 3 2 5 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 167156962888225 0 1 6 7 4 5 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 151020764161825 0 1 6 7 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 167350839020065 0 1 9 8 5 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 111276596430625 0 1 9 8 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 92374454175265 0 1 8 10 11 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 132174481234465 0 1 9 7 6 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e51 G with r6_11|b6_11
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 113838195482880 2 3 5 4 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 113838112711440 1 3 2 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 95039918711040 2 3 7 6 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 151045531837200 1 3 2 5 4 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_1 G r1_10))
                                      · exact Or.inr (fast10 73702991095585 0 1 10 11 7 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 241937573665 0 1 9 6 7 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 113491383549985 0 1 9 7 6 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 92601233047585 0 1 9 10 11 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 75892885330465 0 1 7 11 10 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · rcases e43 G with r5_7|b5_7
                · rcases e22 G with r2_6|b2_6
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 57520508248320 2 3 11 10 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6))
                    · exact Or.inr (fast10 92602086326305 0 1 9 10 11 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 123370944727585 0 1 9 8 5 4 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                · exact Or.inr (fast10 111276605243425 0 1 9 8 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
          · rcases e22 G with r2_6|b2_6
            · rcases e31 G with r3_7|b3_7
              · rcases e12 G with r1_4|b1_4
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167125841294625 0 1 3 6 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_2 G r2_6) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 9896770156065 0 1 3 7 6 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) r4_10 (r10_0 G r0_10))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 105851769811200 2 5 4 9 8 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_2 G r2_6))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 277434677025 0 1 3 9 4 5 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 619640796705 0 1 3 7 6 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 589289694480 1 3 7 6 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_1 G r1_8))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 57176056473360 1 3 11 10 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) (r4_1 G r1_4))
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 442475492385 0 1 3 2 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 92938950631680 2 5 4 10 11 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                                          · rcases e20 G with r2_4|b2_4
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 57683961258240 2 3 11 10 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
                                              · exact Or.inr (fast10 150858320860705 0 1 9 8 3 2 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                            · exact Or.inr (fast10 8811569366305 0 1 8 3 2 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                      · rcases e20 G with r2_4|b2_4
                                        · rcases e2 G with r0_4|b0_4
                                          · rcases e15 G with r1_7|b1_7
                                            · exact Or.inl (fast9 516269106465 0 1 7 6 2 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                            · rcases e41 G with r4_11|b4_11
                                              · rcases e34 G with r3_10|b3_10
                                                · rcases e37 G with r4_7|b4_7
                                                  · rcases e32 G with r3_8|b3_8
                                                    · rcases e53 G with r7_9|b7_9
                                                      · exact Or.inl (fast9 517091177505 0 1 3 2 6 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                                      · rcases e58 G with r9_10|b9_10
                                                        · exact Or.inl (fast9 111340736160000 2 3 8 9 10 11 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_6 G) (r6_2 G r2_6))
                                                        · rcases e59 G with r9_11|b9_11
                                                          · exact Or.inl (fast9 94848061743360 2 3 8 9 11 10 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) (r6_2 G r2_6))
                                                          · rcases e27 G with r2_11|b2_11
                                                            · exact Or.inl (fast9 131942553564705 0 1 3 7 6 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                                            · exact Or.inr (fast10 167496014367265 0 1 7 6 9 8 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 129984299571745 0 1 9 6 7 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 130396185690145 0 1 7 4 5 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 9166340004385 0 1 7 6 9 8 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 169695038144545 0 1 7 6 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 132230862733345 0 1 8 9 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 7986047683105 0 1 8 9 6 7 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 148659998359585 0 1 9 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 94781346191905 0 1 9 8 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 148733012488705 0 2 3 9 8 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 76528572891265 0 6 7 11 10 5 4 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_1 G b1_4) b1_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 129967863142945 0 1 9 8 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 129968014101025 0 1 9 8 5 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
    · exact Or.inr (fast10 148668587180065 0 1 9 4 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
  · exact Or.inr (fast10 148659997376545 0 1 9 8 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))

theorem b910_608 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r3_6 : G.red 3 6) (b2_5 : G.blue 2 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e37 G with r4_7|b4_7
  · rcases e14 G with r1_6|b1_6
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 150634223726625 0 1 6 7 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e39 G with r4_9|b4_9
        · rcases e48 G with r6_8|b6_8
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 158690509750305 0 1 6 8 9 4 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_0 G r0_11))
            · rcases e22 G with r2_6|b2_6
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 150920896016400 1 6 8 9 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_1 G r1_10))
                · rcases e32 G with r3_8|b3_8
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 506866455585 0 1 6 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                    · rcases e31 G with r3_7|b3_7
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 57690157359360 2 3 11 10 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 588467622945 0 1 6 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 653965750305 0 1 6 7 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 57546505724160 2 3 11 10 9 8 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_7 (r7_2 G r2_7))
                                · rcases e42 G with r5_6|b5_6
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 151002497184000 2 6 5 4 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_2 G r2_10))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 509272937505 0 1 6 2 3 8 9 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_7 (r7_0 G r0_7))
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 57619536748800 2 3 11 10 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7))
                                        · rcases e24 G with r2_8|b2_8
                                          · rcases e11 G with r1_3|b1_3
                                            · exact Or.inl (fast9 371669083920 1 3 5 4 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_1 G r1_6))
                                            · exact Or.inr (fast10 186032221345345 0 8 9 1 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 167351796827425 0 1 9 8 2 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 111276035410465 0 1 9 8 10 11 7 6 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_0 G b0_2))
                              · rcases e2 G with r0_4|b0_4
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 113799504417825 0 1 6 2 3 11 10 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_0 G r0_4))
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 53356479989025 0 1 11 3 2 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                        · rcases e54 G with r7_10|b7_10
                                          · exact Or.inl (fast9 113251896087585 0 1 6 2 3 11 10 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_0 G r0_4))
                                          · rcases e44 G with r5_8|b5_8
                                            · exact Or.inl (fast9 579877819425 0 1 6 2 3 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                            · rcases e28 G with r3_4|b3_4
                                              · rcases e50 G with r6_10|b6_10
                                                · exact Or.inl (fast9 92938848264225 0 1 6 10 11 3 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 186042821903905 0 1 9 8 5 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 11220876163105 0 1 9 8 5 4 3 2 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169550283081505 0 1 9 8 4 5 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · rcases e40 G with r4_10|b4_10
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 53356479989025 0 1 11 3 2 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 57838048118305 0 1 11 10 5 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 186025040676385 0 1 9 6 7 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 111275901847585 0 1 9 8 10 11 7 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) b2_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 111275902273825 0 1 9 8 10 11 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_0 G b0_5))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e43 G with r5_7|b5_7
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 131942525263905 0 1 6 7 5 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                        · exact Or.inr (fast10 186040811279905 0 1 9 8 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 169550283822625 0 1 9 8 3 2 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 186324274533505 0 4 5 2 3 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e44 G with r5_8|b5_8
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 443514458145 0 1 6 7 4 9 8 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_0 G r0_3))
                  · exact Or.inr (fast10 111276026013985 0 1 9 8 10 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 169550399145505 0 1 9 8 5 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e46 G with r5_10|b5_10
            · rcases e11 G with r1_3|b1_3
              · rcases e41 G with r4_11|b4_11
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 111639089590305 0 1 3 5 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 95176533491745 0 1 6 3 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 3743219523600 1 3 10 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 111639139918080 2 3 6 5 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) r5_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_2 G r2_8))
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 74101230608400 1 3 10 11 8 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_1 G r1_6))
                              · rcases e31 G with r3_7|b3_7
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167127184453665 0 1 3 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 76454753153040 1 6 3 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_1 G r1_8))
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 148435234271265 0 1 3 7 6 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e22 G with r2_6|b2_6
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 131941489062945 0 1 3 2 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                            · rcases e32 G with r3_8|b3_8
                                              · exact Or.inl (fast9 10185104236800 2 3 8 9 4 7 6 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_2 G r2_10))
                                              · exact Or.inr (fast10 169352828703745 0 4 5 2 3 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 92373599782945 0 1 8 10 11 7 6 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 113264001943585 0 1 8 6 7 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) (b4_0 G b0_4))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 75868574134305 0 1 3 11 10 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 225042921505 0 1 9 8 6 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 111276035410465 0 1 9 8 10 11 7 6 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_0 G b0_2))
                      · exact Or.inr (fast10 132166428170785 0 1 9 8 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 123370345073185 0 1 9 8 6 7 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
              · exact Or.inr (fast10 169696422801985 0 2 3 1 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 132166437571105 0 1 9 8 6 7 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_0 G b0_2))
        · rcases e48 G with r6_8|b6_8
          · rcases e15 G with r1_7|b1_7
            · rcases e4 G with r0_6|b0_6
              · rcases e22 G with r2_6|b2_6
                · rcases e31 G with r3_7|b3_7
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 95074352381985 0 1 7 3 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 653763428385 0 1 7 3 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 94558964170785 0 1 7 3 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 434755878945 0 1 7 3 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 73669584310305 0 1 10 11 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 580782415905 0 1 7 4 5 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                · exact Or.inr (fast10 74149768202785 0 1 10 11 7 6 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e5 G with r0_7|b0_7
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 52779082597665 0 1 11 3 2 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_7 (r7_0 G r0_7))
                                · exact Or.inr (fast10 111276035410465 0 1 9 8 10 11 7 6 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_0 G b0_2))
                              · exact Or.inr (fast10 167351797437985 0 1 9 8 3 2 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                            · exact Or.inr (fast10 57690006395425 0 1 11 10 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 169533102126625 0 1 9 4 5 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169533219538465 0 1 9 4 5 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 148806024036865 0 2 5 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 76373923727905 0 1 7 11 10 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
          · exact Or.inr (fast10 169696426197505 0 2 5 4 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e45 G with r5_9|b5_9
      · rcases e38 G with r4_8|b4_8
        · rcases e40 G with r4_10|b4_10
          · rcases e42 G with r5_6|b5_6
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 57794816712960 2 3 11 10 4 7 6 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_2 G r2_9))
              · rcases e1 G with r0_3|b0_3
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 289781747745 0 1 8 9 5 4 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 507687309345 0 1 7 6 4 8 9 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_0 G r0_3))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 148435233902625 0 1 4 7 6 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 589575708705 0 1 4 7 6 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_3 G r3_6) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 95220556367905 0 1 6 7 11 10 5 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 148806023906320 1 4 5 2 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
                · exact Or.inr (fast10 95138944690465 0 1 6 7 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 111276035410465 0 1 9 8 10 11 7 6 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_0 G b0_2))
          · rcases e52 G with r7_8|b7_8
            · rcases e1 G with r0_3|b0_3
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 167633985146880 3 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11))
                · rcases e33 G with r3_9|b3_9
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 167560405585920 3 6 7 4 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_3 G r3_11))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 167351087861760 3 5 9 8 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 31762716705 0 1 5 4 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 443192481825 0 1 7 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 363082490625 0 3 2 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e41 G with r4_11|b4_11
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 94598923034880 2 3 5 4 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_2 G r2_8))
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 150929550024960 2 3 5 9 8 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_2 G r2_10))
                                        · rcases e32 G with r3_8|b3_8
                                          · rcases e11 G with r1_3|b1_3
                                            · rcases e18 G with r1_10|b1_10
                                              · exact Or.inl (fast9 74148322056225 0 1 10 11 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                              · rcases e8 G with r0_10|b0_10
                                                · exact Or.inl (fast9 150654668977185 0 1 3 2 8 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                                                · rcases e5 G with r0_7|b0_7
                                                  · exact Or.inl (fast9 436215493665 0 1 3 2 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_0 G r0_7))
                                                  · rcases e57 G with r8_11|b8_11
                                                    · exact Or.inl (fast9 106194199322880 2 3 6 7 8 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 r8_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9))
                                                    · exact Or.inr (fast10 146680015224865 0 1 5 4 10 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 148436659090465 0 1 3 2 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 9305486021665 0 1 5 2 3 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 148806023775265 0 1 5 2 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 146460975235105 0 1 9 8 10 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 76592998385680 1 6 7 11 10 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 132166437571105 0 1 9 8 6 7 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_0 G b0_2))
                  · exact Or.inr (fast10 95138944686625 0 1 6 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 94559132952865 0 1 6 7 11 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 113474388101665 0 1 9 8 7 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
        · exact Or.inr (fast10 94589198797345 0 1 6 7 11 10 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
      · exact Or.inr (fast10 95138954086945 0 1 6 7 11 10 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_0 G b0_2))
  · exact Or.inr (fast10 111275901717025 0 1 9 8 10 11 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))

theorem b910_609 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b3_5 : G.blue 3 5) (r4_11 : G.red 4 11) (r7_10 : G.red 7 10) (r5_7 : G.red 5 7) (r4_8 : G.red 4 8) (b2_9 : G.blue 2 9) (r6_11 : G.red 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · rcases e10 G with r1_2|b1_2
    · exact Or.inl (fast9 88613866390305 0 1 2 3 11 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
    · rcases e1 G with r0_3|b0_3
      · exact Or.inl (fast9 53430809206785 0 3 11 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 53430809198625 0 1 11 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e39 G with r4_9|b4_9
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 70988921843745 0 1 3 11 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 53366384697600 2 3 11 6 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 57828822155265 0 6 11 10 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 93012718190625 0 1 7 10 11 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 130041308521345 0 3 2 9 8 10 11 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11) b1_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 57608405228065 0 1 11 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
  · rcases e10 G with r1_2|b1_2
    · rcases e16 G with r1_8|b1_8
      · exact Or.inl (fast9 70409101259280 1 2 3 11 6 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_1 G r1_8))
      · rcases e2 G with r0_4|b0_4
        · exact Or.inl (fast9 87962918929185 0 1 2 3 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
        · rcases e27 G with r2_11|b2_11
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 70409101247265 0 1 2 11 6 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_0 G r0_8))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 158555032592640 2 3 9 8 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_2 G r2_11))
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 75868071801360 1 2 3 11 10 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_1 G r1_6))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 87963455669025 0 1 2 3 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                  · exact Or.inr (fast10 445220275585 0 4 5 3 2 9 8 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8) b1_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 111274022831905 0 1 9 8 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
    · rcases e42 G with r5_6|b5_6
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 57214710063360 2 3 11 10 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_2 G r2_8))
        · rcases e33 G with r3_9|b3_9
          · exact Or.inl (fast9 167278076497920 3 9 8 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11))
          · rcases e2 G with r0_4|b0_4
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 75868039360545 0 1 3 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
              · rcases e9 G with r0_11|b0_11
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 167140637540385 0 1 8 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 167632628416545 0 1 6 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 158910624694305 0 1 6 7 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 158331340883745 0 1 6 4 5 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 167144883290145 0 1 6 8 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_4 G r4_8) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 167844469814305 0 1 3 2 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                          · exact Or.inr (fast10 130330787133985 0 1 3 5 4 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e55 G with r7_11|b7_11
                        · rcases e58 G with r9_10|b9_10
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 166462198382625 0 1 5 4 8 9 10 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_7 G r7_10) r7_11 (r11_0 G r0_11))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 161924703977505 0 1 10 9 8 4 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 r6_11 (r11_0 G r0_11))
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 57546396606720 2 3 11 10 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_2 G r2_7))
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 167633416945665 0 6 7 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 165289534881825 0 1 4 8 9 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 444969736225 0 1 4 5 3 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 158331090208545 0 1 4 6 7 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 158331373324065 0 1 4 5 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e40 G with r4_10|b4_10
                                    · rcases e45 G with r5_9|b5_9
                                      · exact Or.inl (fast9 158692723064865 0 1 4 8 9 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                      · rcases e19 G with r1_11|b1_11
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 158331121665825 0 1 4 5 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 164928090769185 0 1 4 5 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 158692439949345 0 1 4 8 9 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
                                              · rcases e39 G with r4_9|b4_9
                                                · rcases e6 G with r0_8|b0_8
                                                  · exact Or.inl (fast9 53366667804705 0 1 11 5 6 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_0 G r0_8))
                                                  · rcases e20 G with r2_4|b2_4
                                                    · rcases e46 G with r5_10|b5_10
                                                      · rcases e1 G with r0_3|b0_3
                                                        · exact Or.inl (fast9 148435768676385 0 1 4 5 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                                        · rcases e57 G with r8_11|b8_11
                                                          · rcases e53 G with r7_9|b7_9
                                                            · exact Or.inl (fast9 158846769365025 0 1 4 5 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                            · rcases e59 G with r9_11|b9_11
                                                              · rcases e48 G with r6_8|b6_8
                                                                · exact Or.inl (fast9 158910942216225 0 1 4 5 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                · rcases e3 G with r0_5|b0_5
                                                                  · exact Or.inl (fast9 105555390845985 0 1 4 2 3 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                                                  · exact Or.inr (fast10 8067083180065 0 1 6 7 9 8 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_0 G b0_5))
                                                              · exact Or.inr (fast10 151158773527585 0 1 3 2 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                                          · exact Or.inr (fast10 167651196285985 0 1 3 2 7 6 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                                      · exact Or.inr (fast10 9523073934625 0 1 6 7 2 3 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                    · exact Or.inr (fast10 663442765345 0 1 3 5 4 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                                · rcases e6 G with r0_8|b0_8
                                                  · exact Or.inl (fast9 57214710054945 0 1 11 10 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
                                                  · exact Or.inr (fast10 662556927265 0 1 6 7 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 186333706343440 1 6 7 2 3 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                                    · exact Or.inr (fast10 10583931381025 0 1 6 7 2 3 5 4 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 151321419212065 0 1 6 7 2 3 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 53075468755200 2 3 11 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7))
                                · exact Or.inr (fast10 167843031373345 0 1 4 5 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                              · rcases e47 G with r5_11|b5_11
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e4 G with r0_6|b0_6
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 94848068747265 0 4 8 9 11 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 9523073934625 0 1 6 7 2 3 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 444969736225 0 1 4 5 3 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 167843031373345 0 1 4 5 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                · exact Or.inr (fast10 95275263957025 0 1 4 5 11 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_9 (b9_0 G b0_9))
                        · exact Or.inr (fast10 95276383639585 0 1 6 7 11 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 726980196385 0 1 6 7 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e20 G with r2_4|b2_4
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 111051799099425 0 1 6 7 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e31 G with r3_7|b3_7
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 108852809398305 0 1 10 7 6 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 95074269077760 2 3 7 6 11 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                            · rcases e37 G with r4_7|b4_7
                              · rcases e12 G with r1_4|b1_4
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 123160737637665 0 1 8 4 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 150634821276705 0 1 4 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 105555620493345 0 1 4 5 6 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_0 G r0_7))
                                        · exact Or.inr (fast10 186333985269025 0 1 6 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186333448398145 0 7 6 1 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186397290092065 0 1 4 5 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 726980196385 0 1 6 7 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 186333985265185 0 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186196546316065 0 1 6 7 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186332866700065 0 1 2 4 5 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e59 G with r9_11|b9_11
              · rcases e19 G with r1_11|b1_11
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 53075217088545 0 1 11 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 123734623322145 0 1 7 5 4 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 158910373036065 0 1 7 6 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 186332864464225 0 4 5 3 2 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_1 G b1_2) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 509393126785 0 4 5 3 2 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 57608406468385 0 1 11 10 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 76098240677665 0 1 9 11 10 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
      · rcases e55 G with r7_11|b7_11
        · rcases e9 G with r0_11|b0_11
          · rcases e15 G with r1_7|b1_7
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 158356254066465 0 1 7 5 4 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 158837290401825 0 1 7 5 4 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                · rcases e40 G with r4_10|b4_10
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 158837424586785 0 1 7 5 4 8 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_0 G r0_11))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 158331090208545 0 1 4 6 7 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 165289534881825 0 1 4 8 9 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 158331121665825 0 1 4 5 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 164928090769185 0 1 4 5 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · rcases e18 G with r1_10|b1_10
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 158692471406625 0 1 4 8 9 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 126880179290145 0 1 10 4 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 126446387619105 0 1 10 4 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 162064014508065 0 1 10 4 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                                          · rcases e19 G with r1_11|b1_11
                                            · rcases e32 G with r3_8|b3_8
                                              · exact Or.inl (fast9 73695473651745 0 1 10 11 3 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                                              · exact Or.inr (fast10 92786201862400 2 3 8 10 11 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                                            · exact Or.inr (fast10 57864356914465 0 1 11 10 2 3 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 b5_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 5723740206625 0 1 9 8 10 2 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_5 b5_6 (b6_7 G) (b7_0 G b0_7))
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 148796608806945 0 1 4 8 9 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                    · rcases e37 G with r4_7|b4_7
                                      · rcases e47 G with r5_11|b5_11
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 158626832877345 0 1 7 9 8 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 3659489896225 0 1 10 8 9 3 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_0 G b0_6))
                                        · exact Or.inr (fast10 113902705722145 0 1 2 3 5 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 363368833825 0 1 2 8 9 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 3661048617505 0 1 10 8 9 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e31 G with r3_7|b3_7
                          · rcases e50 G with r6_10|b6_10
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 148434980278305 0 1 7 5 4 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 158330620691745 0 1 7 3 2 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 167495944568865 0 1 7 5 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 164407925932065 0 1 7 6 10 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 167843031373345 0 1 4 5 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                · exact Or.inr (fast10 719562429985 0 1 4 5 3 2 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 7176978668065 0 1 4 5 6 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 590142986785 0 1 4 5 3 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                        · exact Or.inr (fast10 132667249219105 0 1 4 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e23 G with r2_7|b2_7
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 141245255319585 0 1 7 5 4 8 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_0 G r0_6))
                        · exact Or.inr (fast10 8066126332705 0 1 2 3 9 8 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 9523106874145 0 1 2 7 6 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 158344175453985 0 1 8 4 5 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 9523106874145 0 1 2 7 6 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 167825853862945 0 1 8 2 3 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
            · rcases e26 G with r2_10|b2_10
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 150858316980480 2 3 9 8 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                · rcases e40 G with r4_10|b4_10
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 163829387768865 0 1 3 2 10 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_7 r7_11 (r11_0 G r0_11))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 150647711473920 2 3 8 4 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e2 G with r0_4|b0_4
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 158330804143905 0 1 6 7 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 63108219674880 2 3 11 4 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_2 G r2_10))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 59375515944225 0 1 11 3 2 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 57608522209825 0 1 11 10 8 9 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 362800624225 0 2 3 8 9 1 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 726727558945 0 1 7 6 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 113903410350625 0 1 7 6 5 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · exact Or.inr (fast10 8350294477345 0 1 7 6 5 4 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · exact Or.inr (fast10 9522820179745 0 1 7 6 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e53 G with r7_9|b7_9
            · rcases e12 G with r1_4|b1_4
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 53366921437440 2 3 11 6 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_2 G r2_8))
                · rcases e5 G with r0_7|b0_7
                  · rcases e50 G with r6_10|b6_10
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 123147856864545 0 1 4 5 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 148797363781665 0 1 4 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                        · exact Or.inr (fast10 186332967093025 0 1 2 3 5 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186040944977185 0 1 9 8 2 3 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186333452588545 0 7 6 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186332865582625 0 1 4 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186334559875585 0 2 3 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 132668943512065 0 2 3 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_610 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b3_5 : G.blue 3 5) (r4_11 : G.red 4 11) (r7_10 : G.red 7 10) (r5_7 : G.red 5 7) (r4_8 : G.red 4 8) (b2_9 : G.blue 2 9) (b6_11 : G.blue 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · rcases e42 G with r5_6|b5_6
    · rcases e10 G with r1_2|b1_2
      · exact Or.inl (fast9 87963488109345 0 1 2 3 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
      · rcases e31 G with r3_7|b3_7
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 57214710063360 2 3 11 10 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_2 G r2_8))
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 167633165291520 3 7 6 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11))
            · rcases e12 G with r1_4|b1_4
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 132304588726305 0 1 4 8 9 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                · rcases e4 G with r0_6|b0_6
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 131943815669025 0 1 4 5 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e15 G with r1_7|b1_7
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 131943878583585 0 1 4 6 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 105916192223265 0 1 4 8 9 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 94558965153825 0 1 7 3 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_0 G r0_6))
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 105554081436705 0 1 7 2 3 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_0 G r0_6))
                                · exact Or.inr (fast10 146744691400960 2 3 5 4 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                        · exact Or.inr (fast10 95138693028385 0 1 7 6 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 92567124838945 0 1 9 10 11 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                  · rcases e13 G with r1_5|b1_5
                    · rcases e46 G with r5_10|b5_10
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 92360993759265 0 1 5 10 11 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · exact Or.inr (fast10 167632744629505 0 4 5 3 2 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                      · exact Or.inr (fast10 167349280859425 0 1 9 8 2 3 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                    · exact Or.inr (fast10 167632744498465 0 1 5 3 2 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
              · rcases e14 G with r1_6|b1_6
                · rcases e9 G with r0_11|b0_11
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 158331340883745 0 1 6 4 5 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 151322019120400 1 4 5 3 2 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
                  · exact Or.inr (fast10 186397290092065 0 1 4 5 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 167632744629520 1 4 5 3 2 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_1 G b1_6))
        · exact Or.inr (fast10 111276277668385 0 1 9 8 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 111274138573345 0 1 9 8 10 11 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
  · rcases e11 G with r1_3|b1_3
    · rcases e3 G with r0_5|b0_5
      · exact Or.inl (fast9 75868040343585 0 1 3 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
      · exact Or.inr (fast10 148806274397185 0 5 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 148806272300065 0 1 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))

theorem b910_611 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b3_5 : G.blue 3 5) (r4_11 : G.red 4 11) (r7_10 : G.red 7 10) (r5_7 : G.red 5 7) (b4_8 : G.blue 4 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e59 G with r9_11|b9_11
  · rcases e14 G with r1_6|b1_6
    · rcases e6 G with r0_8|b0_8
      · exact Or.inl (fast9 123734842540065 0 1 6 7 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
      · rcases e10 G with r1_2|b1_2
        · exact Or.inl (fast9 75868071801360 1 2 3 11 10 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_1 G r1_6))
        · rcases e9 G with r0_11|b0_11
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 158331340883745 0 1 6 4 5 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
            · rcases e49 G with r6_9|b6_9
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 158619139571745 0 1 8 9 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                · rcases e30 G with r3_6|b3_6
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 123734842548480 2 3 6 7 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 167424055836705 0 1 6 9 8 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_5 G r5_8) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 167125824521505 0 1 6 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 130332162723840 3 6 4 5 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 94559938363425 0 1 6 3 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 166577141317665 0 1 6 7 5 4 10 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_9 G r9_10) r9_11 (r11_0 G r0_11))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e57 G with r8_11|b8_11
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 158330584922145 0 1 7 5 4 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_0 G r0_11))
                                        · rcases e55 G with r7_11|b7_11
                                          · rcases e50 G with r6_10|b6_10
                                            · rcases e47 G with r5_11|b5_11
                                              · rcases e25 G with r2_9|b2_9
                                                · exact Or.inl (fast9 149054211498240 2 3 6 4 5 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                                · rcases e19 G with r1_11|b1_11
                                                  · rcases e4 G with r0_6|b0_6
                                                    · rcases e20 G with r2_4|b2_4
                                                      · exact Or.inl (fast9 158331879965985 0 1 6 3 2 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_7 r7_11 (r11_0 G r0_11))
                                                      · rcases e7 G with r0_9|b0_9
                                                        · exact Or.inl (fast9 149054211489825 0 1 6 4 5 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                        · rcases e22 G with r2_6|b2_6
                                                          · rcases e1 G with r0_3|b0_3
                                                            · exact Or.inl (fast9 148435736236065 0 1 6 4 5 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                                            · rcases e11 G with r1_3|b1_3
                                                              · exact Or.inl (fast9 158331913516065 0 1 3 2 6 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_0 G r0_11))
                                                              · rcases e48 G with r6_8|b6_8
                                                                · rcases e42 G with r5_6|b5_6
                                                                  · rcases e33 G with r3_9|b3_9
                                                                    · exact Or.inl (fast9 167333878636800 2 3 9 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_2 G r2_11))
                                                                    · rcases e28 G with r3_4|b3_4
                                                                      · exact Or.inl (fast9 158331879969825 0 1 6 2 3 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_7 r7_11 (r11_0 G r0_11))
                                                                      · rcases e8 G with r0_10|b0_10
                                                                        · exact Or.inl (fast9 115448779133985 0 1 6 2 3 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                                                                        · exact Or.inr (fast10 11648764367905 0 1 7 2 3 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                                                  · exact Or.inr (fast10 727300191265 0 1 3 2 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                                                · exact Or.inr (fast10 727867274785 0 1 3 5 4 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                                          · exact Or.inr (fast10 726729778465 0 1 7 6 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                                    · exact Or.inr (fast10 225928640545 0 1 9 8 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                                                  · exact Or.inr (fast10 57608406468385 0 1 11 10 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 113838114095905 0 1 2 3 5 11 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 7113633563425 0 1 2 7 6 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 95074479899425 0 1 2 7 11 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 92590915094305 0 1 9 10 11 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 76308694074145 0 1 2 11 10 9 8 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 113285225120545 0 1 2 7 6 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e5 G with r0_7|b0_7
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 131943861994785 0 1 6 3 2 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 167127703110945 0 1 6 3 2 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 105851944108065 0 1 6 9 8 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_0 G r0_7))
                                  · exact Or.inr (fast10 94781347174945 0 1 9 8 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 5723588561185 0 1 9 8 10 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 113293814924065 0 1 2 7 6 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 225895086625 0 1 9 8 4 5 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · exact Or.inr (fast10 250526397985 0 1 9 6 7 2 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_0 G b0_8))
          · rcases e39 G with r4_9|b4_9
            · rcases e30 G with r3_6|b3_6
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 123734842548480 2 3 6 7 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                · rcases e40 G with r4_10|b4_10
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 149054211498240 2 3 6 4 5 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                    · exact Or.inr (fast10 186057990034465 0 1 9 2 3 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186040811283745 0 1 9 8 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e5 G with r0_7|b0_7
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 132356182966305 0 1 6 5 4 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                  · exact Or.inr (fast10 185851915485985 0 1 2 3 6 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186333448389985 0 7 6 3 2 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_1 G b1_2) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186332866822945 0 1 2 3 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e5 G with r0_7|b0_7
      · rcases e53 G with r7_9|b7_9
        · rcases e10 G with r1_2|b1_2
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 105916318286625 0 1 2 8 9 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_0 G r0_7))
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 87963455669025 0 1 2 3 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
              · exact Or.inr (fast10 75892131338785 0 1 6 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · rcases e51 G with r6_11|b6_11
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 88251218460705 0 1 8 9 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 53366921437440 2 3 11 6 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_2 G r2_8))
                · rcases e50 G with r6_10|b6_10
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 130331406761985 0 7 5 4 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 53358868373760 2 3 11 6 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 88251218469120 2 3 8 9 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7))
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 130294631104545 0 1 5 4 6 10 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_0 G r0_7))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 75868827758625 0 1 3 11 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 53212841713920 2 3 11 6 8 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_2 G r2_7))
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 57795319046400 2 3 11 10 6 4 5 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 r7_9 (r9_2 G r2_9))
                                      · rcases e37 G with r4_7|b4_7
                                        · rcases e9 G with r0_11|b0_11
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 57657345450240 2 3 11 10 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                                            · rcases e19 G with r1_11|b1_11
                                              · rcases e1 G with r0_3|b0_3
                                                · exact Or.inl (fast9 52778510948385 0 1 11 6 4 5 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                                · rcases e3 G with r0_5|b0_5
                                                  · exact Or.inl (fast9 52778296165665 0 1 11 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                                  · rcases e52 G with r7_8|b7_8
                                                    · exact Or.inl (fast9 57692500918305 0 1 11 10 6 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                                    · rcases e28 G with r3_4|b3_4
                                                      · exact Or.inl (fast9 57177104873505 0 1 11 10 6 4 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_0 G r0_7))
                                                      · exact Or.inr (fast10 434926880545 0 1 6 7 8 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                                              · rcases e7 G with r0_9|b0_9
                                                · rcases e18 G with r1_10|b1_10
                                                  · exact Or.inl (fast9 144655907845665 0 1 10 6 7 2 3 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                                  · rcases e34 G with r3_10|b3_10
                                                    · exact Or.inl (fast9 167264552973825 0 9 4 5 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                    · exact Or.inr (fast10 57827446446625 0 1 11 10 3 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                                · exact Or.inr (fast10 57883282016545 0 1 11 10 8 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_0 G b0_9))
                                          · exact Or.inr (fast10 186057990034465 0 1 9 2 3 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 654567619105 0 1 3 5 4 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e52 G with r7_8|b7_8
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 52779115037985 0 1 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e9 G with r0_11|b0_11
                                          · rcases e45 G with r5_9|b5_9
                                            · exact Or.inl (fast9 53294443855905 0 1 11 6 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                            · rcases e37 G with r4_7|b4_7
                                              · rcases e3 G with r0_5|b0_5
                                                · exact Or.inl (fast9 52778296165665 0 1 11 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                                · rcases e31 G with r3_7|b3_7
                                                  · rcases e27 G with r2_11|b2_11
                                                    · rcases e12 G with r1_4|b1_4
                                                      · exact Or.inl (fast9 111053157664545 0 1 4 6 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                                                      · rcases e47 G with r5_11|b5_11
                                                        · rcases e48 G with r6_8|b6_8
                                                          · exact Or.inl (fast9 53358899822625 0 1 11 5 4 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                          · rcases e1 G with r0_3|b0_3
                                                            · exact Or.inl (fast9 52778542405665 0 1 11 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                                            · rcases e15 G with r1_7|b1_7
                                                              · rcases e57 G with r8_11|b8_11
                                                                · rcases e25 G with r2_9|b2_9
                                                                  · exact Or.inl (fast9 130396096569600 2 3 7 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                                                                  · rcases e33 G with r3_9|b3_9
                                                                    · exact Or.inl (fast9 167333122679040 2 3 9 7 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_2 G r2_11))
                                                                    · rcases e7 G with r0_9|b0_9
                                                                      · exact Or.inl (fast9 130396096561185 0 1 7 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                                                      · rcases e49 G with r6_9|b6_9
                                                                        · exact Or.inl (fast9 158845980966945 0 1 7 5 4 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                                        · rcases e40 G with r4_10|b4_10
                                                                          · rcases e26 G with r2_10|b2_10
                                                                            · exact Or.inl (fast9 164927558337825 0 1 7 3 2 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                                            · rcases e8 G with r0_10|b0_10
                                                                              · exact Or.inl (fast9 115449534108705 0 1 7 2 3 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                                                                              · exact Or.inr (fast10 11355951630625 0 1 6 8 9 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_0 G b0_10))
                                                                          · exact Or.inr (fast10 6893481732385 0 1 6 9 8 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                                                · rcases e26 G with r2_10|b2_10
                                                                  · rcases e8 G with r0_10|b0_10
                                                                    · exact Or.inl (fast9 115449531758625 0 1 7 4 5 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                                                                    · exact Or.inr (fast10 169840192406305 0 1 2 3 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                                                  · exact Or.inr (fast10 92865792877345 0 1 2 10 11 8 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                                                              · exact Or.inr (fast10 434673002785 0 1 7 6 8 9 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                                        · exact Or.inr (fast10 130038733445665 0 1 4 9 8 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 95137831662625 0 1 3 2 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 662556923425 0 1 6 7 3 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 516526807585 0 1 6 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 186332866822945 0 1 2 3 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 434924657185 0 1 6 7 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 57608405228065 0 1 11 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 94589197261345 0 1 6 7 11 10 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 167342249349120 3 8 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 59994373628160 2 3 11 4 5 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_2 G r2_9))
                              · rcases e2 G with r0_4|b0_4
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 78067882340385 0 1 3 11 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e4 G with r0_6|b0_6
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 60750574190625 0 1 11 9 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 185852670465040 1 6 7 2 3 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                                    · exact Or.inr (fast10 509394368545 0 1 3 5 4 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 443515831585 0 1 6 7 2 9 8 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) (b4_0 G b0_4))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e57 G with r8_11|b8_11
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 53139641597985 0 1 11 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 225928640545 0 1 9 8 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 185852670465040 1 6 7 2 3 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                                · exact Or.inr (fast10 167169848534305 0 1 6 7 2 3 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                              · exact Or.inr (fast10 94602081110305 0 1 6 7 11 10 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 662556927265 0 1 6 7 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e39 G with r4_9|b4_9
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 59856083493120 2 3 11 6 7 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 87963455665185 0 1 3 2 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 158619457102080 2 3 8 9 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_2 G r2_11))
                              · rcases e31 G with r3_7|b3_7
                                · rcases e13 G with r1_5|b1_5
                                  · exact Or.inl (fast9 105555619514145 0 1 5 4 6 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 141180830818560 2 3 7 5 4 9 8 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_2 G r2_6))
                                      · rcases e19 G with r1_11|b1_11
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 52778296169505 0 1 11 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e40 G with r4_10|b4_10
                                            · exact Or.inl (fast9 59736829919265 0 1 11 8 9 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_0 G r0_7))
                                            · exact Or.inr (fast10 9019559859745 0 1 9 8 3 2 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 b6_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 185967928698640 1 9 8 4 5 3 2 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_1 G b1_11))
                                    · exact Or.inr (fast10 92384805755425 0 1 6 10 11 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 59856083484705 0 1 11 6 7 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 185852670461200 1 6 7 3 2 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                                  · exact Or.inr (fast10 7732395066145 0 1 2 3 7 6 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 74393169978640 1 6 10 11 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 4831897426465 0 1 6 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 4767472917025 0 1 6 10 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 75892131338785 0 1 6 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 370500147745 0 1 6 7 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 509646025345 0 2 3 5 4 8 9 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9) b1_6 (b6_7 G) (b7_0 G b0_7))
  · exact Or.inr (fast10 76098239437345 0 1 9 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_612 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b3_5 : G.blue 3 5) (r4_11 : G.red 4 11) (r7_10 : G.red 7 10) (b5_7 : G.blue 5 7) (r6_9 : G.red 6 9) (r4_8 : G.red 4 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e55 G with r7_11|b7_11
  · rcases e50 G with r6_10|b6_10
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 53220107362560 2 3 11 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
      · rcases e10 G with r1_2|b1_2
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 88549458592545 0 1 2 3 11 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 87962668253985 0 1 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 95178488562465 0 1 2 3 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 70885583696400 1 2 3 11 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_1 G r1_4))
                · rcases e51 G with r6_11|b6_11
                  · rcases e27 G with r2_11|b2_11
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 70811219669520 1 2 3 11 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 162071749075200 2 3 10 7 6 9 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_2 G r2_11))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 88540902212385 0 1 2 3 11 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                          · exact Or.inr (fast10 5723488544545 0 1 9 8 10 3 2 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_5 b5_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 132667249219105 0 1 4 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 132668692037665 0 1 4 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · rcases e51 G with r6_11|b6_11
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 57828882981120 2 3 11 10 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9))
            · rcases e9 G with r0_11|b0_11
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 158765734428705 0 1 5 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 167488526680065 0 5 4 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 58864255115520 2 3 11 4 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) r4_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 60027872673825 0 1 11 6 7 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_4 G r4_10) r4_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 58864255107105 0 1 11 4 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 166315713626145 0 1 8 9 6 7 10 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_4 G r4_10) r4_11 (r11_0 G r0_11))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 150929503822080 2 3 6 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 164928162312225 0 1 3 6 7 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 60771791142945 0 1 11 9 8 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 167488524582945 0 1 4 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                            · exact Or.inr (fast10 167843031373345 0 1 4 5 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 5723488548385 0 1 9 8 10 2 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_0 G b0_6))
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 57691444150305 0 1 11 10 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 290037851425 0 1 8 9 2 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 92939754021120 2 3 7 10 11 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                                · exact Or.inr (fast10 132668593292065 0 1 2 3 7 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 132668660384545 0 1 2 6 7 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e28 G with r3_4|b3_4
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 148796608815360 2 3 4 8 9 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
                              · exact Or.inr (fast10 57610283817505 0 1 11 10 8 9 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 57608407451425 0 1 11 10 8 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 57610956965665 0 1 11 10 8 9 2 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                    · rcases e31 G with r3_7|b3_7
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 92939754021120 2 3 7 10 11 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                        · exact Or.inr (fast10 5723202652705 0 1 9 8 10 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · exact Or.inr (fast10 5723051694625 0 1 9 8 10 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · rcases e12 G with r1_4|b1_4
                · rcases e4 G with r0_6|b0_6
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 148796608806945 0 1 4 8 9 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                    · exact Or.inr (fast10 186334477042465 0 1 2 3 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186333704246785 0 6 7 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186332865582625 0 1 4 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 111276287068705 0 1 9 8 10 11 6 7 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_0 G b0_2))
    · exact Or.inr (fast10 5722884577825 0 1 9 8 10 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 111275900181025 0 1 9 8 10 11 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_613 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b3_5 : G.blue 3 5) (r4_11 : G.red 4 11) (r7_10 : G.red 7 10) (b5_7 : G.blue 5 7) (r6_9 : G.red 6 9) (b4_8 : G.blue 4 8) (r1_11 : G.red 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e30 G with r3_6|b3_6
    · rcases e21 G with r2_5|b2_5
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 53356536022305 0 1 11 3 2 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 52779115037985 0 1 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e27 G with r2_11|b2_11
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 73667437942305 0 1 10 11 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e59 G with r9_11|b9_11
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 53356535219745 0 1 11 4 5 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 53326471709985 0 1 11 3 2 5 4 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_0 G r0_6))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 57174763525665 0 1 11 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                      · exact Or.inr (fast10 3808035357985 0 1 10 3 2 8 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 76098239437345 0 1 9 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 111276706531105 0 1 9 8 10 11 2 3 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 b5_7 (b7_0 G b0_7))
      · rcases e59 G with r9_11|b9_11
        · rcases e44 G with r5_8|b5_8
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 52802486813985 0 1 11 3 2 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 158909568725520 1 2 3 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_1 G r1_11))
              · rcases e9 G with r0_11|b0_11
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 158909535171585 0 6 3 2 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 53285919916065 0 1 11 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 161109397278720 3 10 7 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_3 G r3_11))
                      · exact Or.inr (fast10 5723590780705 0 1 9 8 10 3 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_0 G b0_7))
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 132377640898560 3 6 4 5 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7))
                  · exact Or.inr (fast10 185853173777185 0 1 2 3 7 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e24 G with r2_8|b2_8
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 53285914428705 0 1 11 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 57754576246305 0 1 11 10 3 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 130332175376640 2 3 6 4 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                  · exact Or.inr (fast10 5723589797665 0 1 9 8 10 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_0 G b0_7))
            · rcases e26 G with r2_10|b2_10
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 94845913827105 0 1 8 9 11 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_6 (r6_0 G r0_6))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 57763132630305 0 1 11 10 2 3 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 60474834327585 0 1 11 4 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 6598566381345 0 1 5 4 7 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_0 G r0_6))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 57725861363745 0 1 11 10 7 4 5 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_0 G r0_6))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 59375926854945 0 1 11 3 2 10 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_4 G r4_10) r4_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 57176635237665 0 1 11 10 2 3 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 (r6_0 G r0_6))
                                · exact Or.inr (fast10 5723051694625 0 1 9 8 10 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 113285218216225 0 1 5 7 6 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e50 G with r6_10|b6_10
                          · rcases e55 G with r7_11|b7_11
                            · rcases e48 G with r6_8|b6_8
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 150993927348480 2 3 6 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10))
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 129742432388385 0 1 6 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 96757177673505 0 1 5 4 11 3 2 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e7 G with r0_9|b0_9
                                          · exact Or.inl (fast9 146854645888545 0 1 6 7 10 2 3 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                          · rcases e42 G with r5_6|b5_6
                                            · rcases e32 G with r3_8|b3_8
                                              · exact Or.inl (fast9 61869154920225 0 1 11 9 8 3 2 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                              · rcases e2 G with r0_4|b0_4
                                                · exact Or.inl (fast9 146236171187745 0 1 6 7 10 2 3 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                                · rcases e27 G with r2_11|b2_11
                                                  · rcases e9 G with r0_11|b0_11
                                                    · rcases e11 G with r1_3|b1_3
                                                      · exact Or.inl (fast9 163827341079585 0 1 3 2 10 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                      · rcases e47 G with r5_11|b5_11
                                                        · rcases e28 G with r3_4|b3_4
                                                          · exact Or.inl (fast9 167125822301985 0 1 6 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                                          · rcases e12 G with r1_4|b1_4
                                                            · exact Or.inl (fast9 167125855725345 0 1 4 5 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                                            · rcases e33 G with r3_9|b3_9
                                                              · exact Or.inl (fast9 164378112456225 0 1 6 7 10 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_9 r9_11 (r11_0 G r0_11))
                                                              · rcases e57 G with r8_11|b8_11
                                                                · rcases e39 G with r4_9|b4_9
                                                                  · exact Or.inl (fast9 151075529498880 2 3 6 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                                                                  · rcases e8 G with r0_10|b0_10
                                                                    · exact Or.inl (fast9 115448776783905 0 1 6 4 5 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                                                                    · rcases e23 G with r2_7|b2_7
                                                                      · rcases e15 G with r1_7|b1_7
                                                                        · exact Or.inl (fast9 158330589238305 0 1 7 2 3 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                                        · exact Or.inr (fast10 11584337638945 0 1 7 4 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                                                      · exact Or.inr (fast10 11584876721185 0 1 3 2 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                                                · rcases e40 G with r4_10|b4_10
                                                                  · exact Or.inl (fast9 164926803363105 0 1 6 3 2 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                                  · exact Or.inr (fast10 149159924872225 0 1 3 2 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                        · exact Or.inr (fast10 148803447042625 0 2 3 1 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                    · rcases e40 G with r4_10|b4_10
                                                      · exact Or.inl (fast9 59373787759905 0 1 11 3 2 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_0 G r0_6))
                                                      · exact Or.inr (fast10 186040811283745 0 1 9 8 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                                  · exact Or.inr (fast10 148666002549025 0 1 9 5 4 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 225075112225 0 1 9 8 4 7 6 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 298369591585 0 1 5 9 8 4 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 516526811425 0 1 6 7 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 225041688865 0 1 9 8 6 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 92373481138465 0 1 8 10 11 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 4412634802465 0 1 8 10 6 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 92373851310625 0 1 8 10 11 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
              · rcases e5 G with r0_7|b0_7
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 132231657971745 0 1 8 9 6 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 131943895548705 0 1 2 3 6 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 123147855881505 0 1 5 4 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 131943861994785 0 1 6 3 2 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 60475438294305 0 1 11 4 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 8827287542305 0 1 6 7 5 4 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 131943898570785 0 1 5 4 6 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                            · rcases e1 G with r0_3|b0_3
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 53221489919265 0 1 11 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 53219079524385 0 1 11 4 5 9 8 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_0 G r0_3))
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 61870983647265 0 1 11 9 8 6 7 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_3 G r3_10) (r3_0 G r0_3))
                                    · rcases e9 G with r0_11|b0_11
                                      · rcases e55 G with r7_11|b7_11
                                        · rcases e47 G with r5_11|b5_11
                                          · rcases e14 G with r1_6|b1_6
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 105555588053025 0 1 6 4 5 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_0 G r0_7))
                                              · rcases e39 G with r4_9|b4_9
                                                · exact Or.inl (fast9 141098323709985 0 1 6 8 9 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                                · rcases e50 G with r6_10|b6_10
                                                  · rcases e27 G with r2_11|b2_11
                                                    · rcases e32 G with r3_8|b3_8
                                                      · exact Or.inl (fast9 132377653297185 0 1 6 3 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                                      · rcases e57 G with r8_11|b8_11
                                                        · rcases e12 G with r1_4|b1_4
                                                          · exact Or.inl (fast9 87963484780065 0 1 4 5 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                                          · rcases e53 G with r7_9|b7_9
                                                            · exact Or.inl (fast9 106135403119905 0 1 6 3 2 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                            · exact Or.inr (fast10 9239821261345 0 1 4 5 7 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                                        · exact Or.inr (fast10 132310765967905 0 1 5 4 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 167413536881185 0 1 8 9 4 5 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 8068502129185 0 1 5 4 9 8 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 8827287542305 0 1 6 7 5 4 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 132164740291105 0 1 9 8 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 131955896392225 0 1 8 4 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 186113825604385 0 1 2 9 8 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e55 G with r7_11|b7_11
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 53221495406625 0 1 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e27 G with r2_11|b2_11
                                      · rcases e14 G with r1_6|b1_6
                                        · rcases e47 G with r5_11|b5_11
                                          · rcases e25 G with r2_9|b2_9
                                            · exact Or.inl (fast9 132356178461985 0 1 6 3 2 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                            · rcases e32 G with r3_8|b3_8
                                              · exact Or.inl (fast9 132377653297185 0 1 6 3 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                              · rcases e39 G with r4_9|b4_9
                                                · exact Or.inl (fast9 141100739592225 0 1 6 8 9 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                                · rcases e9 G with r0_11|b0_11
                                                  · rcases e22 G with r2_6|b2_6
                                                    · rcases e11 G with r1_3|b1_3
                                                      · exact Or.inl (fast9 140739995907105 0 1 3 2 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                                      · rcases e57 G with r8_11|b8_11
                                                        · rcases e33 G with r3_9|b3_9
                                                          · exact Or.inl (fast9 141182336259105 0 1 6 2 3 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                                          · rcases e12 G with r1_4|b1_4
                                                            · exact Or.inl (fast9 87963484780065 0 1 4 5 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                                            · rcases e53 G with r7_9|b7_9
                                                              · exact Or.inl (fast9 106135403123745 0 1 6 2 3 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                              · exact Or.inr (fast10 9239821265185 0 1 4 5 7 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                                        · exact Or.inr (fast10 92865792877345 0 1 2 10 11 8 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                                                    · exact Or.inr (fast10 589826597665 0 1 2 6 7 5 4 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                                                  · exact Or.inr (fast10 186332866822945 0 1 2 3 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 132164740294945 0 1 9 8 4 5 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 8827287546145 0 1 6 7 5 4 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 148666002549025 0 1 9 5 4 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 8810711525665 0 1 8 4 5 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 131955896396065 0 1 8 4 5 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e55 G with r7_11|b7_11
                              · rcases e1 G with r0_3|b0_3
                                · rcases e13 G with r1_5|b1_5
                                  · exact Or.inl (fast9 131943898570785 0 1 5 4 6 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 53257699694625 0 1 11 5 4 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e2 G with r0_4|b0_4
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 53292059430945 0 1 11 5 4 6 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (fast9 52779079268385 0 1 11 5 4 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_7 (r7_0 G r0_7))
                                            · rcases e40 G with r4_10|b4_10
                                              · exact Or.inl (fast9 59375645724705 0 1 11 5 4 10 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                              · exact Or.inr (fast10 10120645315105 0 1 9 8 6 7 5 4 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 225040828705 0 1 9 8 6 7 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_4 (b4_0 G b0_4))
                                    · exact Or.inr (fast10 150858133146145 0 1 9 8 6 7 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                · exact Or.inr (fast10 225040705825 0 1 9 8 6 7 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 150858316974625 0 1 9 8 4 5 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                            · exact Or.inr (fast10 185853558145825 0 1 2 3 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 150647711468065 0 1 8 4 5 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                · rcases e51 G with r6_11|b6_11
                  · rcases e28 G with r3_4|b3_4
                    · rcases e22 G with r2_6|b2_6
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 88248844449825 0 1 8 9 11 4 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_0 G r0_6))
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 57176098240545 0 1 11 10 7 4 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 5723589801505 0 1 9 8 10 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 226180298785 0 1 9 8 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 5723590784545 0 1 9 8 10 2 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_0 G b0_7))
                  · exact Or.inr (fast10 148660248643105 0 1 9 8 5 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 76098239437345 0 1 9 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 225358223905 0 1 9 8 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
  · rcases e26 G with r2_10|b2_10
    · rcases e23 G with r2_7|b2_7
      · rcases e59 G with r9_11|b9_11
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 53285919924480 2 3 11 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
          · rcases e11 G with r1_3|b1_3
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 130332124787745 0 1 3 2 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 129743724229665 0 1 3 2 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 123734870860560 1 3 2 7 6 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 141357406958625 0 1 3 2 7 6 4 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_9 G r9_11) (r9_0 G r0_9))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 158880595583760 1 3 2 7 6 4 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_1 G r1_11))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 167415224739600 1 3 8 9 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 162729172607760 1 3 2 10 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_1 G r1_11))
                            · rcases e39 G with r4_9|b4_9
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 92842563609360 1 3 2 10 11 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                                · exact Or.inr (fast10 509394367105 0 2 3 5 4 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 113490221373985 0 1 9 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 162729172607760 1 3 2 10 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_1 G r1_11))
                        · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 371959738945 0 2 3 1 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 76098239437345 0 1 9 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 225928640545 0 1 9 8 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 5723488548385 0 1 9 8 10 2 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_614 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b3_5 : G.blue 3 5) (r4_11 : G.red 4 11) (b7_10 : G.blue 7 10) (r5_6 : G.red 5 6) (r4_7 : G.red 4 7) (r2_6 : G.red 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e58 G with r9_10|b9_10
    · exact Or.inl (fast9 57544131682560 2 3 11 10 9 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_2 G r2_6))
    · rcases e14 G with r1_6|b1_6
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 106206002107425 0 1 6 2 3 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e8 G with r0_10|b0_10
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 150641771247105 0 8 4 5 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 150633181312545 0 1 4 5 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 150634485806625 0 1 6 4 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (fast10 9523825956385 0 1 4 5 3 2 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e43 G with r5_7|b5_7
            · rcases e12 G with r1_4|b1_4
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 150634253940240 1 4 5 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 158331121665825 0 1 4 5 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 106141577597985 0 1 6 2 3 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 53148231409920 2 3 11 4 9 8 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_2 G r2_6))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 57683961258240 2 3 11 10 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
                              · exact Or.inr (fast10 3742082570785 0 1 10 7 6 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 186042956146465 0 1 9 8 5 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 53358145839360 2 3 11 4 5 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                            · exact Or.inr (fast10 6804646369825 0 1 9 6 7 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 6821759130145 0 1 9 8 7 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e49 G with r6_9|b6_9
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 53294476304640 2 3 11 4 5 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7))
                          · exact Or.inr (fast10 3733409208865 0 1 10 7 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 3712018258465 0 1 10 7 6 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 186025776539425 0 1 9 4 5 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e23 G with r2_7|b2_7
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 158331340883745 0 1 6 4 5 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 186332865704545 0 2 3 5 4 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) (b4_1 G b1_4) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 9523825956385 0 1 4 5 3 2 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · rcases e57 G with r8_11|b8_11
              · rcases e50 G with r6_10|b6_10
                · rcases e28 G with r3_4|b3_4
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 130395295392000 2 3 4 5 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 148472825333025 0 1 4 3 2 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 158845140886800 1 4 5 6 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_1 G r1_11))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 158846765118480 1 4 3 2 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_1 G r1_11))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 94575297533985 0 1 4 8 11 10 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 92865842184225 0 1 6 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 94558126424865 0 1 2 3 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e51 G with r6_11|b6_11
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 53292055479585 0 1 11 3 2 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                          · exact Or.inr (fast10 11585260110625 0 1 2 3 5 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                        · exact Or.inr (fast10 150677775991585 0 1 2 3 5 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                  · rcases e51 G with r6_11|b6_11
                                    · rcases e27 G with r2_11|b2_11
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 113252248012065 0 1 4 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 113249841530145 0 1 4 3 2 11 10 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_0 G r0_5))
                                          · rcases e10 G with r1_2|b1_2
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 141180026499600 1 2 3 4 5 9 8 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_1 G r1_6))
                                              · rcases e4 G with r0_6|b0_6
                                                · exact Or.inl (fast9 131967316476705 0 1 2 3 4 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                · exact Or.inr (fast10 9241061639425 0 4 5 3 2 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 8068106175265 0 1 2 3 9 8 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 113458013685025 0 1 9 3 2 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 169532968686625 0 1 9 2 3 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 57837378107425 0 1 11 10 7 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 158772106908705 0 1 6 2 3 9 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 7178236959265 0 1 4 5 7 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 186332865582625 0 1 4 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 5722514954785 0 1 9 8 10 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 5722884577825 0 1 9 8 10 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 94783225764385 0 1 9 8 11 10 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · rcases e45 G with r5_9|b5_9
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 53148228460800 2 3 11 5 9 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) (r6_2 G r2_6))
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 53221243756800 2 3 11 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
            · exact Or.inr (fast10 129764979415585 0 1 6 7 8 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 6005496781345 0 1 6 7 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
  · rcases e59 G with r9_11|b9_11
    · rcases e14 G with r1_6|b1_6
      · rcases e8 G with r0_10|b0_10
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 151141291917345 0 1 6 4 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e47 G with r5_11|b5_11
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 123734843523105 0 1 6 7 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 150634493248545 0 1 6 2 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e19 G with r1_11|b1_11
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 115448779133985 0 1 6 2 3 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 6821759130145 0 1 9 8 7 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 57218905503265 0 1 11 10 7 2 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_0 G b0_8))
            · exact Or.inr (fast10 129967060982305 0 1 9 8 7 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · rcases e23 G with r2_7|b2_7
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 123734836929825 0 1 6 7 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
            · rcases e19 G with r1_11|b1_11
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 123146436371745 0 1 6 7 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                · rcases e49 G with r6_9|b6_9
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 53285919924480 2 3 11 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 53294476304640 2 3 11 4 5 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 52778543388705 0 1 11 4 5 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 88251250909440 2 3 8 9 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 105555590403105 0 1 6 2 3 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_0 G r0_7))
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 53366701236480 2 3 11 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8))
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 88549381063440 1 6 2 3 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_1 G r1_8))
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 106171649774625 0 1 6 2 3 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                                        · rcases e34 G with r3_10|b3_10
                                          · exact Or.inl (fast9 167127146591760 1 6 5 4 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_5 G r5_6) (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                                          · rcases e51 G with r6_11|b6_11
                                            · rcases e4 G with r0_6|b0_6
                                              · exact Or.inl (fast9 52778328605985 0 1 11 3 2 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_6 (r6_0 G r0_6))
                                              · exact Or.inr (fast10 9022021660705 0 1 9 8 4 5 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 148449795530785 0 1 8 4 5 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 52778328605985 0 1 11 3 2 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_6 (r6_0 G r0_6))
                                      · exact Or.inr (fast10 243107391265 0 1 9 4 5 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 6821759130145 0 1 9 8 7 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 129967060982305 0 1 9 8 7 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 11504477090305 0 2 3 5 4 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 169831601353345 0 2 3 5 4 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 11220877146145 0 1 9 8 4 5 3 2 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_10 (b10_0 G b0_10))
      · exact Or.inr (fast10 5524460902945 0 1 6 7 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 76098239437345 0 1 9 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_615 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (b3_5 : G.blue 3 5) (r4_11 : G.red 4 11) (b7_10 : G.blue 7 10) (r5_6 : G.red 5 6) (r4_7 : G.red 4 7) (b2_6 : G.blue 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e3 G with r0_5|b0_5
  · rcases e12 G with r1_4|b1_4
    · rcases e40 G with r4_10|b4_10
      · rcases e10 G with r1_2|b1_2
        · exact Or.inl (fast9 87962953335585 0 1 2 3 11 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) r4_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 70370767099425 0 1 4 11 3 2 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
          · rcases e9 G with r0_11|b0_11
            · rcases e38 G with r4_8|b4_8
              · rcases e25 G with r2_9|b2_9
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 158764540069665 0 1 4 7 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 141098275272225 0 1 4 8 9 2 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_0 G r0_5))
                    · exact Or.inr (fast10 129967060982305 0 1 9 8 7 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 167633700061185 0 5 6 7 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 158330838550305 0 1 4 7 6 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 158700115560225 0 1 4 7 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 158699046012705 0 1 4 5 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 52802487797025 0 1 11 3 2 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_0 G r0_6))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 158355532515105 0 1 4 5 6 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 57755877509665 0 1 11 10 7 6 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_0 G b0_2))
                        · rcases e2 G with r0_4|b0_4
                          · rcases e33 G with r3_9|b3_9
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 158837890056225 0 1 4 6 7 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                              · rcases e47 G with r5_11|b5_11
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 167486544897825 0 1 4 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 158812409659425 0 1 4 5 6 7 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 105841038938145 0 1 8 9 3 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_0 G r0_6))
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 132302182244385 0 1 4 8 9 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 158836535427105 0 1 6 5 4 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 8131505592865 0 1 6 7 8 9 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 129967060982305 0 1 9 8 7 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 53212372795425 0 1 11 4 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 92360999657505 0 1 4 10 11 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e45 G with r5_9|b5_9
                                      · exact Or.inl (fast9 158846234591265 0 1 4 7 6 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 53139358482465 0 1 11 8 9 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                        · rcases e15 G with r1_7|b1_7
                                          · rcases e8 G with r0_10|b0_10
                                            · exact Or.inl (fast9 150664035827745 0 1 7 6 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                            · exact Or.inr (fast10 11203830376225 0 1 9 4 5 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 4832652401185 0 1 7 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 52778581247265 0 1 11 3 2 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 132313349505280 2 4 5 3 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                              · rcases e30 G with r3_6|b3_6
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 92361251315745 0 1 4 10 11 3 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 92947504914465 0 1 4 10 11 3 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 57837378111265 0 1 11 10 7 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 57610670705185 0 1 11 10 8 9 6 7 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_0 G b0_2))
                                · exact Or.inr (fast10 57764458035745 0 1 11 10 7 6 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                          · exact Or.inr (fast10 5722517178145 0 1 9 8 10 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 158692723064865 0 1 4 8 9 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 92938806976545 0 1 4 10 11 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · exact Or.inr (fast10 148870445155105 0 1 2 3 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 9241063605025 0 1 2 3 5 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · rcases e59 G with r9_11|b9_11
                · rcases e4 G with r0_6|b0_6
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 158911193874465 0 1 4 5 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 88250716127265 0 1 8 9 11 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_4 G r4_11) r4_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 111052977303585 0 1 4 5 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 225643428385 0 1 9 8 4 5 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                        · exact Or.inr (fast10 7922224794145 0 1 9 8 4 5 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                  · exact Or.inr (fast10 8828747137825 0 1 2 3 5 4 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 76098239437345 0 1 9 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · rcases e44 G with r5_8|b5_8
              · rcases e39 G with r4_9|b4_9
                · rcases e45 G with r5_9|b5_9
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 92393346131745 0 1 4 10 11 3 2 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_0 G r0_5))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 515472840225 0 1 4 6 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 92361251315745 0 1 4 10 11 3 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                          · exact Or.inr (fast10 186042958243105 0 1 9 8 2 3 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186043068343585 0 1 9 8 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186025892664865 0 1 9 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186332866822945 0 1 2 3 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186042956146465 0 1 9 8 5 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e52 G with r7_8|b7_8
        · rcases e57 G with r8_11|b8_11
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 87962953335585 0 1 2 3 11 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) r4_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
            · rcases e49 G with r6_9|b6_9
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 140769252053025 0 1 4 5 6 7 8 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_11 (r11_3 G r3_11) (r3_0 G r0_3))
                · rcases e55 G with r7_11|b7_11
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150664856666145 0 1 4 5 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 70885592727585 0 1 4 11 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                      · exact Or.inr (fast10 11221009983265 0 1 9 8 5 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 113251116950305 0 1 2 6 7 11 10 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
              · exact Or.inr (fast10 6804646369825 0 1 9 6 7 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 94781347174945 0 1 9 8 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 6821759130145 0 1 9 8 7 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 9523925501200 1 4 5 3 2 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
  · exact Or.inr (fast10 5722635016225 0 1 9 8 10 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_0 G b0_5))

theorem b910_616 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (r0_4 : G.red 0 4) (r6_8 : G.red 6 8) (r3_5 : G.red 3 5) (r1_7 : G.red 1 7) (b2_9 : G.blue 2 9) (b2_8 : G.blue 2 8) (r4_10 : G.red 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e59 G with r9_11|b9_11
  · exact Or.inl (fast9 132376060035105 0 1 7 6 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
  · rcases e27 G with r2_11|b2_11
    · exact Or.inl (fast9 131942205445665 0 1 7 5 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
    · rcases e4 G with r0_6|b0_6
      · rcases e33 G with r3_9|b3_9
        · exact Or.inl (fast9 434673119265 0 1 7 6 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
        · rcases e46 G with r5_10|b5_10
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 129777692639265 0 1 7 5 4 10 11 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_0 G r0_6))
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 7113426665505 0 1 7 5 4 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
              · rcases e30 G with r3_6|b3_6
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 75867266383905 0 1 7 11 10 4 5 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_6 (r6_0 G r0_6))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 6598030624545 0 1 7 5 4 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_0 G r0_6))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 57176910815265 0 1 11 10 4 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) r3_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e44 G with r5_8|b5_8
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 57176875425825 0 1 11 10 5 3 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                              · exact Or.inr (fast10 111275892316705 0 1 9 8 10 11 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 150856436972065 0 1 9 8 5 4 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                          · exact Or.inr (fast10 70576353352225 0 1 9 11 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 8796973393185 0 1 7 6 2 3 5 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_10 (r10_4 G r4_10) (r4_0 G r0_4))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 443325714465 0 1 7 5 4 9 8 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_0 G r0_3))
                          · exact Or.inr (fast10 111276026013985 0 1 9 8 10 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e3 G with r0_5|b0_5
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 131942274650145 0 1 7 6 3 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                              · rcases e37 G with r4_7|b4_7
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 6599373964065 0 1 2 3 5 10 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_10 (r10_4 G r4_10) r4_7 (r7_6 G) (r6_0 G r0_6))
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 7718938632225 0 1 7 6 8 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 113490221373985 0 1 9 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 62015037348385 0 1 11 5 4 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 88186573752865 0 1 9 8 11 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                            · exact Or.inr (fast10 53327482680865 0 1 11 7 6 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 140945632041505 0 1 9 4 5 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · rcases e55 G with r7_11|b7_11
                  · rcases e52 G with r7_8|b7_8
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 111087067594785 0 1 5 4 10 11 7 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_6 G r6_8) (r6_0 G r0_6))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 76382655086625 0 1 7 11 10 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                        · exact Or.inr (fast10 148803440384545 0 1 5 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 92592918272545 0 1 9 10 11 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 111276026010145 0 1 9 8 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
          · rcases e51 G with r6_11|b6_11
            · rcases e38 G with r4_8|b4_8
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 148434226397985 0 1 2 3 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 148731379187745 0 1 7 9 8 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 129781970829345 0 1 7 5 4 10 11 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_0 G r0_8))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e20 G with r2_4|b2_4
                        · rcases e30 G with r3_6|b3_6
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 653645010465 0 1 7 5 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 158331694175265 0 1 4 2 3 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 148435026461985 0 1 7 3 2 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                · rcases e13 G with r1_5|b1_5
                                  · exact Or.inl (fast9 148434224301345 0 1 5 3 2 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 93022552356385 0 1 5 10 11 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 151158773531425 0 1 2 3 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                        · exact Or.inr (fast10 130403802579745 0 1 2 4 5 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 146741857065505 0 1 4 5 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 148657414707745 0 1 9 8 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · rcases e23 G with r2_7|b2_7
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 35322811425 0 1 7 2 3 5 4 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_0 G r0_6))
                · exact Or.inr (fast10 148657414707745 0 1 9 8 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · rcases e12 G with r1_4|b1_4
                · rcases e39 G with r4_9|b4_9
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 298341077025 0 1 4 9 8 6 7 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_0 G r0_3))
                    · exact Or.inr (fast10 111276277672225 0 1 9 8 10 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 129951086152225 0 1 9 4 5 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                · exact Or.inr (fast10 146741857065505 0 1 4 5 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · rcases e23 G with r2_7|b2_7
        · rcases e46 G with r5_10|b5_10
          · rcases e28 G with r3_4|b3_4
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167126580483105 0 1 7 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 434672074785 0 1 7 6 8 9 5 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_4 (r4_0 G r0_4))
                · rcases e55 G with r7_11|b7_11
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 443321766945 0 1 7 2 3 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 8797225051425 0 1 6 7 2 3 5 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_10 (r10_4 G r4_10) (r4_0 G r0_4))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e53 G with r7_9|b7_9
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 113272053891105 0 1 7 6 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e42 G with r5_6|b5_6
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 53147125481505 0 1 11 7 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 8131254485025 0 1 7 6 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e31 G with r3_7|b3_7
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 8798078583585 0 1 2 3 5 6 7 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                        · rcases e52 G with r7_8|b7_8
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 653758190625 0 1 7 2 3 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 8796973393185 0 1 7 6 2 3 5 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                              · rcases e20 G with r2_4|b2_4
                                                · exact Or.inl (fast9 75867114534945 0 1 7 11 10 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_4 (r4_0 G r0_4))
                                                · exact Or.inr (fast10 186332918121505 0 1 6 2 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 130122912908065 0 1 2 3 9 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 186398409774625 0 1 6 7 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 148803491502625 0 1 6 5 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 181927348836385 0 1 6 7 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 186196546316065 0 1 6 7 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 176404027512865 0 1 6 7 4 5 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_0 G b0_11))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e34 G with r3_10|b3_10
                      · rcases e20 G with r2_4|b2_4
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 113272045535265 0 1 7 6 8 11 10 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_0 G r0_4))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 8131246129185 0 1 7 6 8 9 10 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_3 G r3_10) r3_4 (r4_0 G r0_4))
                            · rcases e13 G with r1_5|b1_5
                              · exact Or.inl (fast9 4400063534625 0 1 5 10 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                              · exact Or.inr (fast10 141036427965985 0 1 5 9 8 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 140946235029025 0 1 9 5 4 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 148659991766305 0 1 9 8 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 148806020641825 0 1 3 2 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 131942207542305 0 1 7 2 3 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
              · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · rcases e39 G with r4_9|b4_9
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 581264028705 0 1 3 2 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
              · rcases e55 G with r7_11|b7_11
                · rcases e37 G with r4_7|b4_7
                  · rcases e53 G with r7_9|b7_9
                    · rcases e42 G with r5_6|b5_6
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 551741375265 0 1 2 3 5 6 7 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_0 G r0_4))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 8796971296545 0 1 7 6 5 3 2 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_0 G r0_4))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 39601984545 0 1 7 2 3 4 5 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_6 r6_8 (r8_0 G r0_8))
                              · rcases e54 G with r7_10|b7_10
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 92385678262305 0 1 7 10 11 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 4768345423905 0 1 7 10 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e12 G with r1_4|b1_4
                                        · rcases e7 G with r0_9|b0_9
                                          · exact Or.inl (fast9 620746724385 0 1 4 2 3 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                          · rcases e9 G with r0_11|b0_11
                                            · exact Or.inl (fast9 158331945833505 0 1 4 2 3 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                            · rcases e1 G with r0_3|b0_3
                                              · exact Or.inl (fast9 435738089505 0 1 4 6 8 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                              · rcases e38 G with r4_8|b4_8
                                                · rcases e41 G with r4_11|b4_11
                                                  · rcases e8 G with r0_10|b0_10
                                                    · exact Or.inl (fast9 9897876083745 0 1 4 2 3 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                                    · rcases e52 G with r7_8|b7_8
                                                      · rcases e34 G with r3_10|b3_10
                                                        · exact Or.inl (fast9 148434948022305 0 1 7 6 5 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                                        · rcases e31 G with r3_7|b3_7
                                                          · rcases e33 G with r3_9|b3_9
                                                            · exact Or.inl (fast9 443321766945 0 1 7 2 3 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                                                            · rcases e5 G with r0_7|b0_7
                                                              · rcases e18 G with r1_10|b1_10
                                                                · exact Or.inl (fast9 3301092648225 0 1 10 4 2 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                                                                · rcases e19 G with r1_11|b1_11
                                                                  · exact Or.inl (fast9 52779115898145 0 1 11 4 2 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                                                                  · rcases e45 G with r5_9|b5_9
                                                                    · exact Or.inl (fast9 517818504225 0 1 4 2 3 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                                                    · rcases e22 G with r2_6|b2_6
                                                                      · exact Or.inl (fast9 582337381665 0 1 4 3 2 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                                      · rcases e13 G with r1_5|b1_5
                                                                        · exact Or.inl (fast9 32618464545 0 1 5 3 2 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                                        · exact Or.inr (fast10 130038895773985 0 1 5 9 8 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_0 G b0_6))
                                                              · rcases e51 G with r6_11|b6_11
                                                                · exact Or.inl (fast9 132238654636065 0 1 7 9 8 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                                                · exact Or.inr (fast10 148806272303905 0 1 2 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                          · exact Or.inr (fast10 130105733055265 0 1 2 8 9 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                                                      · exact Or.inr (fast10 95075979772705 0 1 2 3 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                                  · exact Or.inr (fast10 97482880467745 0 1 2 3 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 95283857343265 0 1 2 3 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 146896475878945 0 1 4 5 10 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 149095501345825 0 1 3 2 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 97201988584225 0 1 2 3 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 130330788117025 0 1 3 4 5 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                      · exact Or.inr (fast10 132375364252705 0 1 3 2 8 9 11 10 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 130316186432545 0 1 3 2 8 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 6621136172065 0 1 3 2 8 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 148806020641825 0 1 3 2 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 14303196705 0 1 8 6 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 148721839217185 0 1 8 9 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 111276596426785 0 1 9 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_617 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (r0_4 : G.red 0 4) (r6_8 : G.red 6 8) (r3_5 : G.red 3 5) (r1_7 : G.red 1 7) (_b2_9 : G.blue 2 9) (b2_8 : G.blue 2 8) (b4_10 : G.blue 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · rcases e44 G with r5_8|b5_8
    · rcases e58 G with r9_10|b9_10
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 148868743299105 0 1 7 6 8 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
        · exact Or.inr (fast10 132164744733985 0 1 9 8 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
      · rcases e4 G with r0_6|b0_6
        · rcases e33 G with r3_9|b3_9
          · exact Or.inl (fast9 434673119265 0 1 7 6 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 123579975401505 0 1 7 6 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
            · rcases e23 G with r2_7|b2_7
              · rcases e13 G with r1_5|b1_5
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 75868603967265 0 1 5 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 75868319319585 0 1 5 11 10 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 654566245665 0 1 5 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 517160846625 0 1 5 3 2 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 30979740705 0 1 7 2 3 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 14902973985 0 1 8 5 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                            · exact Or.inr (fast10 150922298685985 0 1 8 9 7 6 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (fast10 146741856082465 0 1 5 4 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · rcases e42 G with r5_6|b5_6
                · rcases e51 G with r6_11|b6_11
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 148435030267425 0 1 7 5 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 113249837728545 0 1 2 3 5 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 131942355850785 0 1 7 5 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 132238710669345 0 1 7 9 8 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 88550219907105 0 1 7 6 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 113289297395745 0 1 7 4 5 11 10 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_0 G r0_8))
                                    · rcases e14 G with r1_6|b1_6
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 95147337449505 0 1 7 5 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 148641637898785 0 1 9 6 7 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 167569273457185 0 1 6 7 4 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                · rcases e13 G with r1_5|b1_5
                                  · rcases e45 G with r5_9|b5_9
                                    · rcases e14 G with r1_6|b1_6
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 113546188357665 0 1 5 9 8 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                                        · rcases e30 G with r3_6|b3_6
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 296457173025 0 1 5 9 8 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_0 G r0_4))
                                            · rcases e21 G with r2_5|b2_5
                                              · rcases e34 G with r3_10|b3_10
                                                · exact Or.inl (fast9 129742510052385 0 1 5 2 3 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                                                · rcases e22 G with r2_6|b2_6
                                                  · rcases e39 G with r4_9|b4_9
                                                    · exact Or.inl (fast9 579925005345 0 1 5 2 3 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                    · rcases e46 G with r5_10|b5_10
                                                      · rcases e31 G with r3_7|b3_7
                                                        · exact Or.inl (fast9 516358685985 0 1 7 3 2 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                                        · rcases e49 G with r6_9|b6_9
                                                          · rcases e55 G with r7_11|b7_11
                                                            · exact Or.inl (fast9 70369642378785 0 1 7 11 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                            · exact Or.inr (fast10 113912465343265 0 1 2 3 7 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_0 G b0_8))
                                                          · exact Or.inr (fast10 167651196289825 0 1 2 3 7 6 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                                      · exact Or.inr (fast10 167512322229025 0 1 2 3 9 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                                  · exact Or.inr (fast10 167376033183265 0 1 9 7 6 2 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 130403801596705 0 1 2 5 4 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 167651447948065 0 1 2 3 6 7 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 151158203114785 0 1 6 7 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 95219433816865 0 1 2 3 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 146896474895905 0 1 5 4 10 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 97199415968545 0 1 2 3 11 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e52 G with r7_8|b7_8
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150651201257505 0 1 7 8 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 73695067963425 0 1 10 11 5 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 92875335401505 0 1 7 10 11 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 22354163745 0 1 7 6 8 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_4 (r4_0 G r0_4))
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 27788919585 0 1 2 3 5 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                        · rcases e3 G with r0_5|b0_5
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 129743253491745 0 1 7 6 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 123146183726625 0 1 7 6 3 2 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                              · rcases e21 G with r2_5|b2_5
                                                · exact Or.inl (fast9 18078066465 0 1 7 8 6 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                                · rcases e37 G with r4_7|b4_7
                                                  · exact Or.inl (fast9 290033590305 0 1 8 9 5 3 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                  · exact Or.inr (fast10 11203579954465 0 1 9 3 2 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 97199415968545 0 1 2 3 11 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 169549857064225 0 1 9 8 2 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 22354163745 0 1 7 6 8 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_4 (r4_0 G r0_4))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 123146212841505 0 1 7 5 4 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 131942305861665 0 1 7 5 4 6 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 73695067963425 0 1 10 11 5 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                          · rcases e28 G with r3_4|b3_4
                                            · exact Or.inl (fast9 105575471419425 0 1 7 6 8 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 11203577734945 0 1 9 5 4 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 99181683304225 0 1 9 8 11 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 6805497686305 0 1 9 5 4 10 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 148658850929185 0 1 9 8 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 113540010629665 0 1 8 9 3 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e45 G with r5_9|b5_9
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 371636908065 0 1 3 5 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 442521695265 0 1 3 2 5 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                          · exact Or.inr (fast10 92567124838945 0 1 9 10 11 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                      · exact Or.inr (fast10 129951085169185 0 1 9 5 4 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                    · exact Or.inr (fast10 130041274972705 0 1 3 9 8 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                · exact Or.inr (fast10 5723454310945 0 1 9 8 10 4 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
        · rcases e23 G with r2_7|b2_7
          · rcases e54 G with r7_10|b7_10
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 654566376705 0 4 5 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e13 G with r1_5|b1_5
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 443195937825 0 1 7 2 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 123579975401505 0 1 7 6 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 31516603425 0 1 3 2 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e42 G with r5_6|b5_6
                          · rcases e55 G with r7_11|b7_11
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 3669102231585 0 1 10 7 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 52778576205345 0 1 11 5 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 36091544865 0 1 5 3 2 7 6 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_0 G r0_4))
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 76383463153920 2 3 5 11 10 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                                    · exact Or.inr (fast10 129965878511905 0 1 9 8 4 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 148870445151265 0 1 3 2 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 8130550838305 0 1 3 2 8 9 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 130316186432545 0 1 3 2 8 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 111776527317025 0 1 5 4 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 132167317349665 0 1 9 8 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 111276596426785 0 1 9 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 148657413724705 0 1 9 8 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 146458392566305 0 1 9 8 10 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))

theorem b910_618 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (r0_4 : G.red 0 4) (r6_8 : G.red 6 8) (r3_5 : G.red 3 5) (b1_7 : G.blue 1 7) (r6_9 : G.red 6 9) (r0_6 : G.red 0 6) (b1_2 : G.blue 1 2) (r4_9 : G.red 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e26 G with r2_10|b2_10
  · rcases e57 G with r8_11|b8_11
    · exact Or.inl (fast9 129776886105345 0 4 5 3 2 10 11 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_0 G r0_6))
    · rcases e59 G with r9_11|b9_11
      · exact Or.inl (fast9 130292282180865 0 4 5 3 2 10 11 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_0 G r0_6))
      · rcases e50 G with r6_10|b6_10
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 57174763529505 0 1 11 10 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 5499546842145 0 1 3 2 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167126896895745 0 4 6 7 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 10403572097280 2 3 5 7 6 8 9 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_2 G r2_10))
                · rcases e44 G with r5_8|b5_8
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 3848448463905 0 1 10 2 3 5 4 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_0 G r0_6))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 10185387352320 2 3 8 9 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_2 G r2_10))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e13 G with r1_5|b1_5
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 6599338444065 0 1 5 3 2 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                            · exact Or.inr (fast10 111566876088865 0 1 7 4 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 146741856082465 0 1 5 4 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 7731819223585 0 1 7 6 5 4 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 148657413724705 0 1 9 8 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 146742725089825 0 1 7 6 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · rcases e27 G with r2_11|b2_11
    · rcases e18 G with r1_10|b1_10
      · exact Or.inl (fast9 73667437946145 0 1 10 11 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
      · rcases e58 G with r9_10|b9_10
        · exact Or.inl (fast9 113799607764225 0 4 5 3 2 11 10 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_0 G r0_6))
        · rcases e38 G with r4_8|b4_8
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 52811075638305 0 1 11 2 3 5 4 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_0 G r0_6))
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150634222479105 0 4 6 7 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e51 G with r6_11|b6_11
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 87962918925345 0 1 3 2 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 140750529783585 0 1 8 4 5 3 2 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_0 G r0_6))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 113251999433985 0 4 5 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 158628046905600 2 3 4 9 8 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) r6_11 (r11_2 G r2_11))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 73669585036545 0 4 10 11 2 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 148657413724705 0 1 9 8 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 158701058269440 2 3 5 4 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_2 G r2_11))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 167559679975680 2 3 5 4 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_2 G r2_11))
                          · exact Or.inr (fast10 148658850929185 0 1 9 8 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 11036042543905 0 1 2 3 4 5 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 b8_10 (b10_0 G b0_10))
                · rcases e32 G with r3_8|b3_8
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 113251999433985 0 4 5 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 146460112886305 0 1 9 8 10 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 95074268518945 0 1 7 6 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · rcases e46 G with r5_10|b5_10
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 167486602748160 2 3 6 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
              · rcases e13 G with r1_5|b1_5
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 105555133285665 0 1 5 3 2 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · exact Or.inr (fast10 111276026010145 0 1 9 8 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 148867864893985 0 1 5 4 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 148657414707745 0 1 9 8 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · rcases e44 G with r5_8|b5_8
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 581268221985 0 1 3 5 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
        · rcases e51 G with r6_11|b6_11
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 74109753557025 0 1 10 11 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 53357794885665 0 1 11 6 7 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 225642178305 0 4 9 8 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e40 G with r4_10|b4_10
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 111703630291200 2 3 5 4 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_2 G r2_9))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 148795001536545 0 1 5 8 9 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 74321816059905 0 4 10 11 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 132302276993280 2 3 5 8 9 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4))
                          · exact Or.inr (fast10 132667248239905 0 1 5 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e7 G with r0_9|b0_9
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 653964502785 0 4 6 7 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 111703630168065 0 4 5 3 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 653714941185 0 4 7 6 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e45 G with r5_9|b5_9
                                · rcases e13 G with r1_5|b1_5
                                  · exact Or.inl (fast9 579925001505 0 1 5 3 2 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 132668320867600 1 5 4 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                                · exact Or.inr (fast10 76454720584225 0 1 3 11 10 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e13 G with r1_5|b1_5
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 132287512707105 0 1 5 4 9 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                    · rcases e38 G with r4_8|b4_8
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 151067005550625 0 1 5 4 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 132581449531425 0 1 5 4 8 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                          · rcases e30 G with r3_6|b3_6
                                            · rcases e20 G with r2_4|b2_4
                                              · exact Or.inl (fast9 652956026145 0 1 5 3 2 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e25 G with r2_9|b2_9
                                                · exact Or.inl (fast9 414870619425 0 1 5 3 2 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                                                · rcases e3 G with r0_5|b0_5
                                                  · rcases e46 G with r5_10|b5_10
                                                    · exact Or.inl (fast9 93011916029985 0 1 5 10 11 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                                                    · rcases e28 G with r3_4|b3_4
                                                      · exact Or.inl (fast9 509359767585 0 1 5 3 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                                      · exact Or.inr (fast10 9522537452560 1 7 6 2 3 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                                                  · exact Or.inr (fast10 75868041459745 0 1 3 11 10 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) (b5_0 G b0_5))
                                            · exact Or.inr (fast10 113838980618785 0 1 7 6 3 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 113976134882320 1 7 6 2 3 11 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_1 G b1_9))
                                  · exact Or.inr (fast10 111276848085025 0 1 9 8 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e55 G with r7_11|b7_11
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 151068834136065 0 4 5 6 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e58 G with r9_10|b9_10
                                        · exact Or.inl (fast9 95074624077825 0 4 5 7 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                        · rcases e52 G with r7_8|b7_8
                                          · rcases e9 G with r0_11|b0_11
                                            · rcases e46 G with r5_10|b5_10
                                              · exact Or.inl (fast9 93013794750465 0 4 5 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e37 G with r4_7|b4_7
                                                · rcases e54 G with r7_10|b7_10
                                                  · exact Or.inl (fast9 167561508552705 0 4 5 6 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e32 G with r3_8|b3_8
                                                    · exact Or.inl (fast9 158765734313985 0 4 5 3 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                                                    · exact Or.inr (fast10 113475334461985 0 1 9 8 3 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                                · exact Or.inr (fast10 75868607560225 0 1 3 11 10 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 181861803661345 0 1 5 4 10 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_0 G b0_11))
                                          · exact Or.inr (fast10 76310982441505 0 1 3 11 10 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 93086556555280 1 5 4 10 11 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_1 G b1_9))
                                  · exact Or.inr (fast10 76375406950945 0 1 3 11 10 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                              · exact Or.inr (fast10 76454720584225 0 1 3 11 10 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e21 G with r2_5|b2_5
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 579877815585 0 1 6 3 2 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                            · exact Or.inr (fast10 132668368905505 0 1 6 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 62298507396385 0 1 11 3 2 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 132668402459425 0 1 2 7 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 75868860201505 0 1 3 11 10 4 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
          · rcases e5 G with r0_7|b0_7
            · rcases e7 G with r0_9|b0_9
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 654566376705 0 4 5 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 654568473345 0 4 2 3 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57827562749985 0 1 11 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 92868336287745 0 4 5 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                        · rcases e13 G with r1_5|b1_5
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 92979183747105 0 1 5 10 11 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_0 G r0_9))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 444935258145 0 1 5 3 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                              · rcases e42 G with r5_6|b5_6
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 3743471173665 0 1 10 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e38 G with r4_8|b4_8
                                        · rcases e54 G with r7_10|b7_10
                                          · exact Or.inl (fast9 5052327985185 0 1 5 10 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 146460112886305 0 1 9 8 10 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 94588937738785 0 1 7 6 11 10 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 167568154573345 0 1 3 4 5 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                · exact Or.inr (fast10 150635078236705 0 1 3 4 5 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                          · exact Or.inr (fast10 132668689941520 1 5 4 2 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 509359572225 0 4 5 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 76592745744400 1 7 6 11 10 5 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (fast10 97483745158945 0 1 7 6 11 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 146461220173345 0 1 9 8 10 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
      · rcases e40 G with r4_10|b4_10
        · rcases e51 G with r6_11|b6_11
          · rcases e28 G with r3_4|b3_4
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 225644274945 0 4 9 8 2 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 111703630291200 2 3 5 4 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_2 G r2_9))
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 581268221985 0 1 3 5 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 290068979745 0 1 8 9 4 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) r3_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 3670176694305 0 1 10 4 9 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 53212841705505 0 1 11 6 8 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_0 G r0_7))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 225042401025 0 4 9 8 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_0 G r0_5))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 111704167153665 0 7 5 4 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 444934206465 0 5 3 2 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 76592160650785 0 1 3 11 10 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e37 G with r4_7|b4_7
                              · rcases e22 G with r2_6|b2_6
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 57174748653345 0 1 11 10 4 3 2 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_0 G r0_5))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 296463075105 0 1 4 9 8 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_0 G r0_5))
                                    · rcases e54 G with r7_10|b7_10
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 111631723003905 0 4 5 7 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 111567298494465 0 4 5 7 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                          · rcases e30 G with r3_6|b3_6
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 148435834651905 0 4 5 3 2 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                              · exact Or.inr (fast10 123581782788385 0 1 4 5 8 9 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_0 G b0_7))
                                            · exact Or.inr (fast10 130041560204065 0 1 2 9 8 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 150657256617505 0 1 4 5 8 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                · exact Or.inr (fast10 76375943821345 0 1 3 11 10 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 94590758109985 0 1 2 3 11 10 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_0 G b0_7))
                            · exact Or.inr (fast10 94590908515105 0 1 2 3 11 10 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e22 G with r2_6|b2_6
                        · rcases e41 G with r4_11|b4_11
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 94572840026145 0 1 8 6 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 3299765286945 0 1 10 7 5 4 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_0 G r0_6))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 76383460204800 2 3 4 11 10 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 92874527351040 2 3 5 10 11 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                                  · exact Or.inr (fast10 150930261571105 0 1 7 9 8 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                          · exact Or.inr (fast10 148803448026145 0 1 3 2 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 131980932965665 0 1 7 6 2 3 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_0 G b0_5))
                      · exact Or.inr (fast10 92948203071265 0 1 7 10 11 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
            · exact Or.inr (fast10 150856436972065 0 1 9 8 5 4 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
          · rcases e20 G with r2_4|b2_4
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 654568473345 0 4 2 3 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 97483745158945 0 1 7 6 11 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 94588946156065 0 1 7 6 11 10 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
        · exact Or.inr (fast10 148657413724705 0 1 9 8 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))

theorem b910_619 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (_r5_7 : G.red 5 7) (r0_4 : G.red 0 4) (r6_8 : G.red 6 8) (r3_5 : G.red 3 5) (b1_7 : G.blue 1 7) (r6_9 : G.red 6 9) (r0_6 : G.red 0 6) (b1_2 : G.blue 1 2) (b4_9 : G.blue 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e13 G with r1_5|b1_5
  · rcases e37 G with r4_7|b4_7
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 414585537825 0 1 5 3 2 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
      · rcases e50 G with r6_10|b6_10
        · rcases e27 G with r2_11|b2_11
          · exact Or.inl (fast9 113249835631905 0 1 5 3 2 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 28038481185 0 1 5 3 2 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
            · rcases e46 G with r5_10|b5_10
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 92773562253345 0 1 5 10 11 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 92387015196705 0 1 5 10 11 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e51 G with r6_11|b6_11
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 6599338444065 0 1 5 3 2 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 113537553334305 0 1 8 9 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 57202645205025 0 1 11 10 5 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 6960115679265 0 1 5 8 9 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 360881682465 0 1 5 8 9 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_0 G r0_4))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e11 G with r1_3|b1_3
                                          · exact Or.inl (fast9 442474509345 0 1 3 2 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e18 G with r1_10|b1_10
                                            · exact Or.inl (fast9 3300804613665 0 1 10 5 3 2 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                            · rcases e1 G with r0_3|b0_3
                                              · rcases e33 G with r3_9|b3_9
                                                · exact Or.inl (fast9 371635863585 0 1 5 3 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                · rcases e47 G with r5_11|b5_11
                                                  · rcases e23 G with r2_7|b2_7
                                                    · exact Or.inl (fast9 362760149025 0 1 5 8 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                                    · rcases e21 G with r2_5|b2_5
                                                      · exact Or.inl (fast9 436061414145 0 3 2 5 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                      · exact Or.inr (fast10 76373118433825 0 1 3 11 10 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 130038733814305 0 1 3 9 8 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                              · rcases e47 G with r5_11|b5_11
                                                · rcases e21 G with r2_5|b2_5
                                                  · rcases e34 G with r3_10|b3_10
                                                    · exact Or.inl (fast9 6599338447905 0 1 5 2 3 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                    · rcases e45 G with r5_9|b5_9
                                                      · rcases e33 G with r3_9|b3_9
                                                        · exact Or.inl (fast9 414585541665 0 1 5 2 3 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                        · rcases e32 G with r3_8|b3_8
                                                          · exact Or.inl (fast9 28038485025 0 1 5 2 3 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                          · rcases e14 G with r1_6|b1_6
                                                            · rcases e28 G with r3_4|b3_4
                                                              · exact Or.inl (fast9 360881686305 0 1 5 8 9 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_0 G r0_4))
                                                              · rcases e54 G with r7_10|b7_10
                                                                · rcases e9 G with r0_11|b0_11
                                                                  · exact Or.inl (fast9 167127750300705 0 1 5 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                                                  · rcases e52 G with r7_8|b7_8
                                                                    · exact Or.inl (fast9 148732187246625 0 1 5 9 8 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                                    · exact Or.inr (fast10 186179048081185 0 1 7 8 9 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                                                · exact Or.inr (fast10 92866588748065 0 1 7 10 11 8 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                                            · rcases e54 G with r7_10|b7_10
                                                              · rcases e52 G with r7_8|b7_8
                                                                · exact Or.inl (fast9 148732187246625 0 1 5 9 8 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                                · exact Or.inr (fast10 167560683235105 0 1 6 7 8 9 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                                              · exact Or.inr (fast10 6005488920865 0 1 6 7 10 8 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 167568154600225 0 1 2 4 5 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                                  · exact Or.inr (fast10 167568153617185 0 1 2 5 4 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                                · exact Or.inr (fast10 132229164804385 0 1 8 9 4 5 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                        · rcases e8 G with r0_10|b0_10
                                          · rcases e1 G with r0_3|b0_3
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 150634824221985 0 1 5 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                              · rcases e33 G with r3_9|b3_9
                                                · exact Or.inl (fast9 371635863585 0 1 5 3 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                · rcases e47 G with r5_11|b5_11
                                                  · exact Or.inl (fast9 151003340079105 0 4 7 6 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_0 G r0_10))
                                                  · exact Or.inr (fast10 92921624238625 0 1 8 10 11 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 167633446020385 0 1 7 6 2 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 134794126058785 0 1 7 6 2 3 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 113903405128225 0 1 7 6 3 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                · exact Or.inr (fast10 95137831666465 0 1 2 3 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 148666003528225 0 1 9 4 5 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 6599338447905 0 1 5 2 3 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                          · exact Or.inr (fast10 88468618742305 0 1 7 6 11 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                        · exact Or.inr (fast10 97200277330465 0 1 7 6 11 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 158845948529185 0 1 7 6 5 4 9 8 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_2 G b2_11) (b2_0 G b0_2))
              · rcases e6 G with r0_8|b0_8
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 113289832169505 0 1 5 4 7 11 10 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_0 G r0_8))
                  · exact Or.inr (fast10 76455524895265 0 1 7 11 10 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                · exact Or.inr (fast10 95219432833825 0 1 2 3 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e6 G with r0_8|b0_8
          · rcases e47 G with r5_11|b5_11
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 76280887836705 0 1 5 11 10 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
              · rcases e21 G with r2_5|b2_5
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 588531520545 0 1 5 2 3 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (fast10 6005237258785 0 1 7 6 10 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 6005246659105 0 1 7 6 10 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
            · exact Or.inr (fast10 111670029978145 0 1 7 6 10 11 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_0 G b0_2))
          · exact Or.inr (fast10 111712971814945 0 1 7 6 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
    · exact Or.inr (fast10 148804242545185 0 1 7 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 148803440384545 0 1 5 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))

theorem b910_620 (b0_2 : G.blue 0 2) (_r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (r0_4 : G.red 0 4) (r6_8 : G.red 6 8) (b3_5 : G.blue 3 5) (r4_11 : G.red 4 11) (r1_6 : G.red 1 6) (r2_4 : G.red 2 4) (_b9_10 : G.blue 9 10) (r7_11 : G.red 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · exact Or.inl (fast9 94559124682785 0 1 6 7 11 10 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 (r4_0 G r0_4))
  · rcases e59 G with r9_11|b9_11
    · exact Or.inl (fast9 105915831877665 0 1 6 8 9 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
    · rcases e38 G with r4_8|b4_8
      · rcases e8 G with r0_10|b0_10
        · exact Or.inl (fast9 150652208873505 0 1 6 8 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_4 G r4_8) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e52 G with r7_8|b7_8
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 434916390945 0 1 6 7 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 18579167265 0 1 6 8 7 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
              · rcases e44 G with r5_8|b5_8
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 73698795651105 0 1 10 11 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 148456675541025 0 1 6 7 8 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 581587706640 1 3 2 4 5 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 31197848865 0 1 6 7 2 3 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 298825746465 0 1 6 9 8 5 4 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_7 (r7_0 G r0_7))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 92390711427105 0 1 6 10 11 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 298291103265 0 1 6 9 8 2 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 132378022392865 0 1 3 2 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 113613168259105 0 1 3 8 9 11 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_0 G b0_7))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 92390711427105 0 1 6 10 11 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 26899740705 0 1 6 7 5 8 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_3 G r3_8) (r3_2 G) r2_4 (r4_0 G r0_4))
                              · exact Or.inr (fast10 113613025065505 0 1 3 8 9 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e31 G with r3_7|b3_7
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 19651790625 0 1 6 8 5 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_0 G r0_7))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 31197845025 0 1 6 7 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 3881195034145 0 1 10 5 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e40 G with r4_10|b4_10
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 131960273436705 0 1 5 8 6 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                · exact Or.inr (fast10 4834106317345 0 1 5 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 88477460201505 0 1 6 7 11 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 3713121229345 0 1 10 5 4 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 59669989530145 0 1 11 9 8 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 132148974149665 0 1 9 6 7 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 11585259261985 0 1 4 5 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 169532366159905 0 1 9 6 7 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e50 G with r6_10|b6_10
                  · rcases e15 G with r1_7|b1_7
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 111704382308385 0 1 7 6 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 92940458852385 0 1 6 10 11 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                        · exact Or.inr (fast10 148666003528225 0 1 9 4 5 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e30 G with r3_6|b3_6
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 132239409610785 0 1 6 9 8 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                          · exact Or.inr (fast10 148657413724705 0 1 9 8 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 169905489989665 0 1 7 6 3 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169695037653025 0 1 7 6 9 8 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e31 G with r3_7|b3_7
                      · rcases e15 G with r1_7|b1_7
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 516520760865 0 1 6 7 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 654563300385 0 1 4 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e39 G with r4_9|b4_9
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 363243931425 0 1 6 8 9 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_0 G r0_7))
                                  · exact Or.inr (fast10 132167574249505 0 1 9 8 5 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 148666003528225 0 1 9 4 5 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 113902537103905 0 1 4 5 3 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                        · exact Or.inr (fast10 146742725089825 0 1 7 6 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · rcases e12 G with r1_4|b1_4
                        · rcases e3 G with r0_5|b0_5
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 113268280000545 0 1 6 8 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 7922475507745 0 1 9 8 5 4 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                          · exact Or.inr (fast10 130331950723585 0 2 3 7 6 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                        · exact Or.inr (fast10 11431210872865 0 1 4 5 8 9 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 10120961892385 0 1 9 8 5 4 7 6 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_0 G b0_3))
          · rcases e50 G with r6_10|b6_10
            · rcases e30 G with r3_6|b3_6
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 73668722522145 0 1 10 11 7 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_0 G r0_4))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 95212029476865 0 4 5 7 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 129744570500385 0 1 6 3 2 10 11 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_0 G r0_4))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 111052629553185 0 1 3 6 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 132166495576320 2 3 9 8 4 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                              · rcases e51 G with r6_11|b6_11
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 93013473173760 2 3 6 10 11 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_2 G r2_9))
                                  · rcases e4 G with r0_6|b0_6
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 92360638175265 0 1 6 10 11 7 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e49 G with r6_9|b6_9
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 131956047356160 2 3 8 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                                          · rcases e12 G with r1_4|b1_4
                                            · rcases e16 G with r1_8|b1_8
                                              · exact Or.inl (fast9 131956047347745 0 1 8 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                              · rcases e40 G with r4_10|b4_10
                                                · rcases e6 G with r0_8|b0_8
                                                  · exact Or.inl (fast9 106142990794785 0 1 4 5 7 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
                                                  · rcases e10 G with r1_2|b1_2
                                                    · exact Or.inl (fast9 131943090438945 0 1 2 3 6 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                                    · rcases e39 G with r4_9|b4_9
                                                      · rcases e31 G with r3_7|b3_7
                                                        · exact Or.inl (fast9 131943157158945 0 1 4 2 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                        · rcases e28 G with r3_4|b3_4
                                                          · rcases e24 G with r2_8|b2_8
                                                            · exact Or.inl (fast9 106142990803200 2 3 4 5 7 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 r7_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_2 G r2_8))
                                                            · rcases e53 G with r7_9|b7_9
                                                              · exact Or.inl (fast9 132303934390305 0 1 4 8 9 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                              · rcases e23 G with r2_7|b2_7
                                                                · exact Or.inl (fast9 131943157155105 0 1 4 3 2 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                                · rcases e47 G with r5_11|b5_11
                                                                  · rcases e3 G with r0_5|b0_5
                                                                    · exact Or.inl (fast9 140739477722145 0 1 4 2 3 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                                                    · exact Or.inr (fast10 74038535821345 0 1 10 11 9 8 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_0 G b0_5))
                                                                  · exact Or.inr (fast10 169613904082465 0 1 8 9 7 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                                                          · rcases e47 G with r5_11|b5_11
                                                            · rcases e44 G with r5_8|b5_8
                                                              · exact Or.inl (fast9 123443960021025 0 1 4 9 8 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                                              · exact Or.inr (fast10 169904617898785 0 1 2 3 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                                            · exact Or.inr (fast10 134728835744545 0 1 2 3 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                                                      · exact Or.inr (fast10 151157084668705 0 1 2 3 5 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                                · exact Or.inr (fast10 94845771684385 0 1 8 9 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 151139903560225 0 1 4 5 3 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 148667407309345 0 1 9 6 7 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 113630238487585 0 1 3 2 9 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 111778788815905 0 1 3 2 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 169906305774625 0 1 3 2 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 11219904792865 0 1 9 8 7 6 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 169549478920225 0 1 9 8 7 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 76100243855905 0 1 9 11 10 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 148658850929185 0 1 9 8 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 76098239437345 0 1 9 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_621 (b0_2 : G.blue 0 2) (_r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (r0_4 : G.red 0 4) (r6_8 : G.red 6 8) (b3_5 : G.blue 3 5) (r4_11 : G.red 4 11) (r1_6 : G.red 1 6) (r2_4 : G.red 2 4) (b9_10 : G.blue 9 10) (b7_11 : G.blue 7 11) (r3_6 : G.red 3 6) (r6_10 : G.red 6 10) (r4_8 : G.red 4 8) (b0_9 : G.blue 0 9) (b9_11 : G.blue 9 11) (b1_8 : G.blue 1 8) (r4_9 : G.red 4 9) (b1_2 : G.blue 1 2) (r4_7 : G.red 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e42 G with r5_6|b5_6
  · rcases e1 G with r0_3|b0_3
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 506861033505 0 1 6 5 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 442436524065 0 1 6 5 4 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
        · rcases e13 G with r1_5|b1_5
          · exact Or.inl (fast9 433862449185 0 1 5 6 8 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
          · rcases e5 G with r0_7|b0_7
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 436283581185 0 3 2 6 8 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_0 G r0_7))
              · exact Or.inr (fast10 151322270647585 0 1 5 3 2 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
            · exact Or.inr (fast10 167635261080865 0 1 5 3 2 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
    · rcases e22 G with r2_6|b2_6
      · rcases e11 G with r1_3|b1_3
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 40674604065 0 1 3 2 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_0 G r0_8))
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 9897624548385 0 1 3 2 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_0 G r0_10))
            · rcases e49 G with r6_9|b6_9
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167125891494945 0 1 3 2 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 509356618785 0 1 3 2 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 579911365665 0 1 3 2 6 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                    · exact Or.inr (fast10 167635263177505 0 1 2 3 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
              · exact Or.inr (fast10 99546185089825 0 1 2 3 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
        · rcases e34 G with r3_10|b3_10
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 129776782758945 0 1 6 2 3 10 11 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_0 G r0_4))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57174731085345 0 1 11 10 3 2 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167125822305825 0 1 6 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e40 G with r4_10|b4_10
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 9156921226785 0 1 6 8 9 2 3 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_0 G r0_4))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 129742431409185 0 1 6 2 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 148435194438945 0 1 6 7 2 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e12 G with r1_4|b1_4
                            · rcases e49 G with r6_9|b6_9
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 9092596987425 0 1 4 9 8 2 3 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 7185597944865 0 1 4 2 3 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 6599344346145 0 1 4 2 3 10 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 111340326787105 0 1 8 9 10 11 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_0 G b0_5))
                              · exact Or.inr (fast10 167569306723105 0 1 2 7 6 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                            · exact Or.inr (fast10 141465221289505 0 1 4 5 3 2 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 148806020641825 0 1 3 2 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 184271282520865 0 1 2 3 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
          · rcases e4 G with r0_6|b0_6
            · rcases e33 G with r3_9|b3_9
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 141098316556065 0 1 6 8 9 3 2 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_0 G r0_4))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 141179920929825 0 1 6 2 3 9 8 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_0 G r0_4))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 588498826785 0 1 4 5 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 9157021493025 0 1 4 8 9 3 2 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_0 G r0_6))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 444680328225 0 1 4 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 414591439905 0 1 4 2 3 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                              · exact Or.inr (fast10 113474388662305 0 1 9 8 7 11 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_0 G b0_5))
                            · exact Or.inr (fast10 111714112652065 0 1 2 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 132667249219105 0 1 4 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e57 G with r8_11|b8_11
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 73688905320225 0 1 10 11 8 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_0 G r0_6))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 151075525297185 0 1 6 2 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_4 r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 111630545912865 0 1 6 2 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 132311719092480 2 3 7 4 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 132310913713185 0 1 4 2 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 132310917906465 0 1 4 5 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 113548600737825 0 1 4 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 167570838668065 0 1 2 3 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                              · exact Or.inr (fast10 132668859830305 0 1 4 5 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 94845771684385 0 1 8 9 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 99546185089825 0 1 2 3 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · rcases e40 G with r4_10|b4_10
                  · rcases e19 G with r1_11|b1_11
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 57213393925665 0 1 11 10 4 2 3 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_6 r6_8 (r8_0 G r0_8))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 57174731089185 0 1 11 10 2 3 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 53356530001185 0 1 11 4 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 57177155139105 0 1 11 10 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 53148231401505 0 1 11 4 9 8 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 167635263177505 0 1 2 3 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                        · exact Or.inr (fast10 151021619790625 0 1 2 3 9 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e27 G with r2_11|b2_11
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 131958626145825 0 1 6 8 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 73667405505825 0 1 10 11 2 3 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 131942520018465 0 1 6 7 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150633181308705 0 1 4 5 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 95146528146465 0 1 4 2 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e51 G with r6_11|b6_11
                                      · rcases e28 G with r3_4|b3_4
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 94560306005025 0 1 4 2 11 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) (r6_0 G r0_6))
                                          · rcases e54 G with r7_10|b7_10
                                            · exact Or.inl (fast9 113251996353825 0 1 4 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                            · rcases e44 G with r5_8|b5_8
                                              · exact Or.inl (fast9 167559680958720 2 3 4 5 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_2 G r2_11))
                                              · exact Or.inr (fast10 113976897717025 0 1 2 3 7 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 167559614112000 2 3 6 5 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) r5_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_2 G r2_11))
                                          · exact Or.inr (fast10 169904617898785 0 1 2 3 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 134794696475425 0 1 2 3 7 6 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 132668859830305 0 1 4 5 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e9 G with r0_11|b0_11
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 167125855725345 0 1 4 5 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 167151654884385 0 1 4 2 3 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 167127747351585 0 1 4 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e51 G with r6_11|b6_11
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 167495252247585 0 1 4 2 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 167125875643425 0 1 4 2 3 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_5 G r5_6) r5_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e28 G with r3_4|b3_4
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 167559676757025 0 1 4 2 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e15 G with r1_7|b1_7
                                              · exact Or.inl (fast9 167126690456865 0 1 7 4 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                              · exact Or.inr (fast10 76592963418145 0 1 7 11 10 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 149159925859105 0 1 2 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 146962624037665 0 1 2 3 10 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                            · rcases e32 G with r3_8|b3_8
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 9092596983585 0 1 4 9 8 3 2 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 579975996705 0 1 4 5 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                  · rcases e28 G with r3_4|b3_4
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 3878506751265 0 1 10 4 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 35857331745 0 1 4 5 7 2 3 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_0 G r0_6))
                                        · rcases e51 G with r6_11|b6_11
                                          · rcases e8 G with r0_10|b0_10
                                            · exact Or.inl (fast9 150658980467745 0 1 4 2 3 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 506965742625 0 1 4 2 3 8 9 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_0 G r0_6))
                                              · exact Or.inr (fast10 169614706239265 0 1 8 9 5 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 113903690359585 0 1 2 7 6 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 186332865717025 0 1 2 5 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 588498822945 0 1 4 5 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 3887063131425 0 1 10 4 2 3 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e51 G with r6_11|b6_11
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 111639202563105 0 1 4 2 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
                                          · rcases e15 G with r1_7|b1_7
                                            · exact Or.inl (fast9 589333554465 0 1 7 4 2 3 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 588518741025 0 1 4 2 3 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_0 G r0_8))
                                              · exact Or.inr (fast10 76373922191905 0 1 7 11 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                        · rcases e23 G with r2_7|b2_7
                                          · exact Or.inl (fast9 590138787105 0 1 4 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 113976704795425 0 1 2 7 6 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
                                  · rcases e51 G with r6_11|b6_11
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 151067002340385 0 1 4 2 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 151002577830945 0 1 4 2 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e15 G with r1_7|b1_7
                                            · exact Or.inl (fast9 150634016040225 0 1 7 4 2 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 150633201226785 0 1 4 2 3 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_0 G r0_10))
                                              · rcases e13 G with r1_5|b1_5
                                                · exact Or.inl (fast9 150633213879585 0 1 5 4 2 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                                · rcases e23 G with r2_7|b2_7
                                                  · exact Or.inl (fast9 150634821272865 0 1 4 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                  · exact Or.inr (fast10 132668858582305 0 1 5 3 2 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                      · rcases e18 G with r1_10|b1_10
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 3878506747425 0 1 10 4 3 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                          · rcases e25 G with r2_9|b2_9
                                            · exact Or.inl (fast9 3814082237985 0 1 10 4 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                            · rcases e5 G with r0_7|b0_7
                                              · exact Or.inl (fast9 3301026784545 0 1 10 6 2 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                                              · rcases e47 G with r5_11|b5_11
                                                · exact Or.inl (fast9 73667435726625 0 1 10 11 5 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_0 G r0_6))
                                                · rcases e3 G with r0_5|b0_5
                                                  · exact Or.inl (fast9 3300809532705 0 1 10 4 2 3 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                                  · rcases e23 G with r2_7|b2_7
                                                    · exact Or.inl (fast9 3300302030625 0 1 10 4 5 7 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_0 G r0_6))
                                                    · exact Or.inr (fast10 111341128943905 0 1 8 9 10 11 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_0 G b0_7))
                                        · rcases e26 G with r2_10|b2_10
                                          · rcases e31 G with r3_7|b3_7
                                            · exact Or.inl (fast9 8797590611745 0 1 4 5 7 3 2 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 111052980421665 0 1 4 2 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_0 G r0_6))
                                              · rcases e44 G with r5_8|b5_8
                                                · exact Or.inl (fast9 151067006542080 2 3 4 5 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_2 G r2_10))
                                                · rcases e53 G with r7_9|b7_9
                                                  · exact Or.inl (fast9 151046873882880 2 3 4 5 7 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 r7_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_2 G r2_10))
                                                  · exact Or.inr (fast10 169833749562145 0 1 2 3 5 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_0 G b0_10))
                                          · rcases e24 G with r2_8|b2_8
                                            · rcases e45 G with r5_9|b5_9
                                              · exact Or.inl (fast9 436097713185 0 1 4 2 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                                              · rcases e31 G with r3_7|b3_7
                                                · exact Or.inl (fast9 35857327905 0 1 4 5 7 3 2 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_0 G r0_6))
                                                · rcases e5 G with r0_7|b0_7
                                                  · exact Or.inl (fast9 509356492065 0 1 4 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                                  · exact Or.inr (fast10 167570838668065 0 1 2 3 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                            · rcases e25 G with r2_9|b2_9
                                              · rcases e44 G with r5_8|b5_8
                                                · exact Or.inl (fast9 371673203745 0 1 4 2 9 8 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_0 G r0_6))
                                                · rcases e31 G with r3_7|b3_7
                                                  · exact Or.inl (fast9 551253403425 0 1 4 5 7 3 2 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_0 G r0_6))
                                                  · rcases e5 G with r0_7|b0_7
                                                    · exact Or.inl (fast9 444931982625 0 1 4 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                    · exact Or.inr (fast10 167635263177505 0 1 2 3 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                              · rcases e3 G with r0_5|b0_5
                                                · rcases e44 G with r5_8|b5_8
                                                  · exact Or.inl (fast9 515506394145 0 1 4 2 3 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                                  · rcases e15 G with r1_7|b1_7
                                                    · rcases e23 G with r2_7|b2_7
                                                      · exact Or.inl (fast9 580777301025 0 1 7 2 3 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                                      · exact Or.inr (fast10 169550281729825 0 1 9 8 5 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                                    · exact Or.inr (fast10 76592965514785 0 1 7 11 10 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_0 G b0_9))
                                                · rcases e52 G with r7_8|b7_8
                                                  · rcases e15 G with r1_7|b1_7
                                                    · exact Or.inl (fast9 361733981985 0 1 7 8 9 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_0 G r0_6))
                                                    · exact Or.inr (fast10 76373924288545 0 1 7 11 10 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 113474388662305 0 1 9 8 7 11 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_0 G b0_5))
                                    · rcases e23 G with r2_7|b2_7
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 363294062625 0 1 4 8 9 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_7 (r7_0 G r0_7))
                                        · exact Or.inr (fast10 148870696813345 0 1 2 3 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 113976704795425 0 1 2 7 6 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 76446280384545 0 1 4 11 10 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 186397292315425 0 1 2 3 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 184271283503905 0 1 2 3 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 132667249219105 0 1 4 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 132230852680225 0 1 8 9 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 149159924876065 0 1 2 3 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 146744436343585 0 1 2 3 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 111340450523425 0 1 8 9 10 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
  · exact Or.inr (fast10 151322272744225 0 1 2 3 5 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))

theorem b910_622 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (r0_4 : G.red 0 4) (r6_8 : G.red 6 8) (b3_5 : G.blue 3 5) (r4_11 : G.red 4 11) (b1_6 : G.blue 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · rcases e54 G with r7_10|b7_10
    · rcases e20 G with r2_4|b2_4
      · rcases e5 G with r0_7|b0_7
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 582337508385 0 1 3 2 4 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 148659103146240 2 3 9 8 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57618463260705 0 1 11 10 7 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
              · rcases e39 G with r4_9|b4_9
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 74249616556065 0 1 10 11 4 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 131956769882145 0 1 8 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 129756675252480 2 3 8 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 76383463276545 0 4 5 11 10 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                          · rcases e37 G with r4_7|b4_7
                            · rcases e23 G with r2_7|b2_7
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 74249616564480 2 3 10 11 4 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7))
                                · rcases e55 G with r7_11|b7_11
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 141100739600640 2 3 6 8 9 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_2 G r2_7))
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 434664609825 0 1 7 6 8 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 148868734451745 0 1 7 6 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                          · rcases e52 G with r7_8|b7_8
                                            · rcases e42 G with r5_6|b5_6
                                              · rcases e8 G with r0_10|b0_10
                                                · exact Or.inl (fast9 151067757576225 0 1 7 6 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_0 G r0_10))
                                                · rcases e31 G with r3_7|b3_7
                                                  · rcases e26 G with r2_10|b2_10
                                                    · exact Or.inl (fast9 129743186380065 0 1 7 3 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                                    · rcases e7 G with r0_9|b0_9
                                                      · exact Or.inl (fast9 653764396065 0 1 7 2 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_4 (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                                      · rcases e40 G with r4_10|b4_10
                                                        · rcases e25 G with r2_9|b2_9
                                                          · exact Or.inl (fast9 370298913825 0 1 7 2 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                                          · rcases e38 G with r4_8|b4_8
                                                            · rcases e12 G with r1_4|b1_4
                                                              · rcases e6 G with r0_8|b0_8
                                                                · exact Or.inl (fast9 94598672351265 0 1 4 5 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                                                                · rcases e9 G with r0_11|b0_11
                                                                  · exact Or.inl (fast9 158331411059745 0 1 4 2 3 7 6 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_0 G r0_11))
                                                                  · rcases e59 G with r9_11|b9_11
                                                                    · exact Or.inl (fast9 141246798692385 0 1 4 5 6 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                                                    · rcases e28 G with r3_4|b3_4
                                                                      · rcases e10 G with r1_2|b1_2
                                                                        · exact Or.inl (fast9 36899734305 0 1 2 3 4 5 6 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                                                        · rcases e45 G with r5_9|b5_9
                                                                          · exact Or.inl (fast9 132304594993185 0 1 4 8 9 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                                                          · rcases e51 G with r6_11|b6_11
                                                                            · exact Or.inl (fast9 88543271780385 0 1 4 5 11 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                                            · exact Or.inr (fast10 167568322085665 0 1 2 3 5 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                                                      · rcases e13 G with r1_5|b1_5
                                                                        · exact Or.inl (fast9 70813679419425 0 1 5 11 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                                        · exact Or.inr (fast10 186332864599585 0 1 5 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                                              · exact Or.inr (fast10 113902537103905 0 1 4 5 3 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                                            · exact Or.inr (fast10 150856437955105 0 1 9 8 4 5 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                                        · exact Or.inr (fast10 130468226085505 0 2 3 5 4 10 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11) b1_8 (b8_9 G) (b9_0 G b0_9))
                                                  · rcases e27 G with r2_11|b2_11
                                                    · exact Or.inl (fast9 167561508552960 2 4 5 6 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_2 G r2_11))
                                                    · exact Or.inr (fast10 167633697659425 0 1 6 7 3 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                              · rcases e28 G with r3_4|b3_4
                                                · rcases e21 G with r2_5|b2_5
                                                  · exact Or.inl (fast9 92359788955425 0 1 7 10 11 5 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) r3_4 (r4_0 G r0_4))
                                                  · exact Or.inr (fast10 111338614454305 0 1 8 9 10 11 3 2 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 b5_6 (b6_0 G b0_6))
                                                · exact Or.inr (fast10 111338614976545 0 1 8 9 10 11 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) b5_6 (b6_0 G b0_6))
                                            · exact Or.inr (fast10 148868985559585 0 1 6 7 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 130041308525185 0 2 3 9 8 10 11 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11) b1_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 95138944686625 0 1 6 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 111276596426785 0 1 9 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 92374453215265 0 1 8 10 11 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e42 G with r5_6|b5_6
                        · rcases e23 G with r2_7|b2_7
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 3669102240000 2 3 10 7 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 131956768907520 2 3 8 6 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 435738089505 0 1 4 6 8 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 132377670254625 0 1 4 6 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                    · rcases e28 G with r3_4|b3_4
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 444931982625 0 1 4 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                        · rcases e38 G with r4_8|b4_8
                                          · rcases e55 G with r7_11|b7_11
                                            · rcases e58 G with r9_10|b9_10
                                              · exact Or.inl (fast9 9305403359265 0 1 4 5 6 8 9 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                              · rcases e52 G with r7_8|b7_8
                                                · rcases e10 G with r1_2|b1_2
                                                  · exact Or.inl (fast9 36899734305 0 1 2 3 4 5 6 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                                  · rcases e8 G with r0_10|b0_10
                                                    · exact Or.inl (fast9 150660830134305 0 1 4 5 6 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                                    · rcases e40 G with r4_10|b4_10
                                                      · rcases e9 G with r0_11|b0_11
                                                        · exact Or.inl (fast9 167153504550945 0 1 4 5 6 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                                                        · rcases e31 G with r3_7|b3_7
                                                          · rcases e26 G with r2_10|b2_10
                                                            · exact Or.inl (fast9 150660830142720 2 3 4 5 6 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 r6_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10))
                                                            · rcases e27 G with r2_11|b2_11
                                                              · exact Or.inl (fast9 167153504559360 2 3 4 5 6 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 r6_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_2 G r2_11))
                                                              · rcases e7 G with r0_9|b0_9
                                                                · exact Or.inl (fast9 654563300385 0 1 4 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                                                · rcases e22 G with r2_6|b2_6
                                                                  · exact Or.inl (fast9 582337381665 0 1 4 3 2 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                                  · exact Or.inr (fast10 132667301450785 0 1 6 2 3 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                          · exact Or.inr (fast10 186333985265185 0 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                                      · exact Or.inr (fast10 134574219281185 0 1 2 3 8 9 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_0 G b0_10))
                                                · exact Or.inr (fast10 148868985559585 0 1 6 7 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 97200528988705 0 1 6 7 11 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 93011818527265 0 1 3 10 11 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 95137825004065 0 1 4 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 132668089979920 1 6 7 2 3 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                        · exact Or.inr (fast10 95137875139105 0 1 6 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 111276604268560 1 3 9 8 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_1 G b1_6))
                · exact Or.inr (fast10 57608405228065 0 1 11 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 76375943819905 0 2 3 11 10 8 9 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 111274021714465 0 1 9 8 10 11 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
    · rcases e59 G with r9_11|b9_11
      · rcases e20 G with r2_4|b2_4
        · rcases e6 G with r0_8|b0_8
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 73707953651745 0 1 10 11 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_0 G r0_8))
            · rcases e42 G with r5_6|b5_6
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 40674604065 0 1 3 2 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 74012613484800 2 3 10 11 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 92949367096065 0 4 2 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 123735159078945 0 1 5 4 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 590395736865 0 1 2 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 151141060050945 0 4 5 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 53366953869345 0 1 11 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 92949370241025 0 4 5 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e39 G with r4_9|b4_9
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 590395745025 0 3 2 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 123735160061985 0 1 4 5 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                          · rcases e9 G with r0_11|b0_11
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 158546442650625 0 8 9 2 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                              · exact Or.inr (fast10 113902537103905 0 1 4 5 3 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 185819734553185 0 2 3 5 4 1 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 148803440384545 0 1 5 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 5524460902945 0 1 6 7 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 150634223729185 0 1 6 7 4 5 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                    · exact Or.inr (fast10 146460112886305 0 1 9 8 10 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 5722632919585 0 1 9 8 10 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 76529455346305 0 2 3 11 10 7 6 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6) b1_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 111051807488545 0 1 6 7 10 11 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
      · exact Or.inr (fast10 146742976748065 0 1 6 7 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 148804561050145 0 1 6 7 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
end WildCycles.Offset
