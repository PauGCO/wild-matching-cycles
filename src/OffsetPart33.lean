import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_685 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (b1_7 : G.blue 1 7) (r5_8 : G.red 5 8) (r9_11 : G.red 9 11) (r5_10 : G.red 5 10) (b0_6 : G.blue 0 6) (r0_3 : G.red 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e30 G with r3_6|b3_6
  · exact Or.inl (fast9 105915909967905 0 1 5 8 9 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
  · rcases e23 G with r2_7|b2_7
    · exact Or.inl (fast9 105915775752225 0 1 5 8 9 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
    · rcases e22 G with r2_6|b2_6
      · exact Or.inl (fast9 92360707971105 0 1 5 10 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
      · rcases e38 G with r4_8|b4_8
        · rcases e27 G with r2_11|b2_11
          · exact Or.inl (fast9 123579097454625 0 1 5 4 8 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
          · rcases e8 G with r0_10|b0_10
            · rcases e16 G with r1_8|b1_8
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 123581244936225 0 1 5 4 8 9 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
                · rcases e45 G with r5_9|b5_9
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 115965462577185 0 1 5 4 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 70738115008545 0 1 5 11 9 8 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 111548893796385 0 1 5 8 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 97892025434145 0 1 6 7 11 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_8 r8_10 (r10_0 G r0_10))
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 115965529423905 0 1 5 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 150656550961185 0 1 5 4 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 580732099105 0 1 7 4 5 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 132375190474785 0 1 5 4 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                        · exact Or.inr (fast10 129743354156065 0 1 7 2 3 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 92801361549345 0 1 5 10 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                    · exact Or.inr (fast10 507788215585 0 1 7 3 2 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 133476849549345 0 1 5 4 8 9 11 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_7 G r7_11) r7_10 (r10_0 G r0_10))
                · exact Or.inr (fast10 132231741855265 0 1 8 9 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · rcases e16 G with r1_8|b1_8
              · rcases e39 G with r4_9|b4_9
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 92784187379745 0 1 8 10 11 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                  · exact Or.inr (fast10 169325669742625 0 1 7 6 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169737980311585 0 1 7 6 4 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169614533220385 0 1 8 9 3 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e42 G with r5_6|b5_6
          · rcases e18 G with r1_10|b1_10
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 109214451105825 0 1 10 8 9 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
              · exact Or.inr (fast10 516279592225 0 1 7 6 2 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 127977143703585 0 1 5 10 8 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
              · exact Or.inr (fast10 74182843524385 0 1 10 11 2 3 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_0 G b0_6))
          · exact Or.inr (fast10 443364693025 0 1 7 2 3 9 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_0 G b0_6))

theorem b910_686 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (b1_7 : G.blue 1 7) (r5_8 : G.red 5 8) (r9_11 : G.red 9 11) (r5_10 : G.red 5 10) (b0_6 : G.blue 0 6) (_b0_3 : G.blue 0 3) (r2_5 : G.red 2 5) (b3_6 : G.blue 3 6) (r4_10 : G.red 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e14 G with r1_6|b1_6
  · exact Or.inl (fast9 127979441291280 1 5 4 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
  · rcases e5 G with r0_7|b0_7
    · exact Or.inl (fast9 146744271962145 0 1 5 4 10 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
    · rcases e22 G with r2_6|b2_6
      · exact Or.inl (fast9 127979441291520 2 5 4 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
      · rcases e16 G with r1_8|b1_8
        · rcases e31 G with r3_7|b3_7
          · exact Or.inl (fast9 78435508035840 2 3 7 11 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
          · rcases e26 G with r2_10|b2_10
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 92949117403920 1 5 2 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 130330785039120 1 5 2 3 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                · rcases e8 G with r0_10|b0_10
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 98145916157985 0 1 8 9 11 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e24 G with r2_8|b2_8
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 115964120159265 0 1 5 2 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 115811514581025 0 1 5 8 9 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 148434980280865 0 1 7 5 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 589540260385 0 1 6 7 5 4 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                      · exact Or.inr (fast10 445126300705 0 1 6 2 3 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_0 G b0_7))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e57 G with r8_11|b8_11
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 128131761661200 1 5 4 10 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 130330787128080 1 3 2 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 113289764800545 0 1 5 6 7 11 10 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_0 G r0_8))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 113631953160225 0 1 5 4 9 11 10 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 169806705098785 0 1 7 6 5 4 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 80480547897600 2 8 9 11 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_2 G r2_10))
                                · rcases e41 G with r4_11|b4_11
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 130395211629345 0 1 2 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e2 G with r0_4|b0_4
                                          · exact Or.inl (fast9 132375191814945 0 1 2 5 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (fast9 76455524893200 1 2 7 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_1 G r1_8))
                                            · exact Or.inr (fast10 662372242465 0 1 7 2 3 4 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 169540948363105 0 8 9 6 7 1 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 662338815265 0 1 7 3 2 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 169325704529185 0 1 7 3 2 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169832469267745 0 1 7 6 2 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169841092740385 0 1 7 3 2 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169325705512225 0 1 7 3 2 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e47 G with r5_11|b5_11
              · rcases e57 G with r8_11|b8_11
                · rcases e9 G with r0_11|b0_11
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 166060621181985 0 1 3 2 5 4 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 163163780677665 0 1 5 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 158909498414625 0 1 5 4 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 165506567918625 0 1 5 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 162742877356065 0 1 8 10 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                              · rcases e41 G with r4_11|b4_11
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 163853005784865 0 1 5 4 10 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 150633971087905 0 1 7 6 5 4 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                · exact Or.inr (fast10 111053518615585 0 1 3 2 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 162740612466465 0 1 8 10 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 76448958264865 0 1 3 11 10 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e43 G with r5_7|b5_7
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 131968326500385 0 1 5 7 6 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 149079475617825 0 1 5 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 113264001818880 2 3 8 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 93013542109200 1 5 4 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                              · exact Or.inr (fast10 186042531469345 0 1 9 8 3 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 185819131574305 0 1 6 4 5 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186252129237025 0 1 7 6 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 151076598733345 0 1 6 7 3 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
              · exact Or.inr (fast10 113252437891105 0 1 6 4 5 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_0 G b0_7))
        · rcases e8 G with r0_10|b0_10
          · rcases e39 G with r4_9|b4_9
            · rcases e43 G with r5_7|b5_7
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 10411006374945 0 1 3 2 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 78435508035840 2 3 7 11 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 115964120159265 0 1 5 2 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 115794334973985 0 1 5 4 9 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e27 G with r2_11|b2_11
                          · rcases e25 G with r2_9|b2_9
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 10411004285985 0 1 5 2 3 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 151066888111905 0 1 5 4 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 115965529423905 0 1 5 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 580698675745 0 1 7 6 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 150929621266465 0 1 3 9 8 4 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                            · exact Or.inr (fast10 132231993517345 0 1 8 9 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 132231993513505 0 1 8 9 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 290570278945 0 1 8 9 5 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 290574587425 0 1 8 9 3 2 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 115964120159265 0 1 5 2 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e47 G with r5_11|b5_11
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 115811514581025 0 1 5 8 9 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                  · exact Or.inr (fast10 148721933589025 0 1 8 9 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 105843722309665 0 1 8 9 3 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e47 G with r5_11|b5_11
            · rcases e27 G with r2_11|b2_11
              · rcases e39 G with r4_9|b4_9
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 78435508035840 2 3 7 11 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 148805856272640 2 3 5 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e3 G with r0_5|b0_5
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 97199414326305 0 1 3 2 11 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 95146414113825 0 1 5 2 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e45 G with r5_9|b5_9
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 62016199852065 0 1 11 7 6 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                    · rcases e51 G with r6_11|b6_11
                                      · rcases e35 G with r3_11|b3_11
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 97199414330145 0 1 2 3 11 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 113868176643105 0 1 5 2 3 11 10 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_0 G r0_9))
                                            · rcases e26 G with r2_10|b2_10
                                              · exact Or.inl (fast9 58780932375585 0 1 11 2 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                              · rcases e57 G with r8_11|b8_11
                                                · rcases e9 G with r0_11|b0_11
                                                  · rcases e42 G with r5_6|b5_6
                                                    · rcases e17 G with r1_9|b1_9
                                                      · exact Or.inl (fast9 111256842569505 0 1 9 4 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                      · rcases e25 G with r2_9|b2_9
                                                        · exact Or.inl (fast9 167538087904545 0 1 5 3 2 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                        · rcases e37 G with r4_7|b4_7
                                                          · exact Or.inl (fast9 158846483300385 0 1 5 6 7 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                          · rcases e41 G with r4_11|b4_11
                                                            · rcases e53 G with r7_9|b7_9
                                                              · exact Or.inl (fast9 164336189571105 0 1 5 4 10 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
                                                              · rcases e28 G with r3_4|b3_4
                                                                · exact Or.inl (fast9 158845074035745 0 1 5 2 3 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                                · exact Or.inr (fast10 11284574079265 0 1 8 9 6 7 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_0 G b0_10))
                                                            · exact Or.inr (fast10 169670368314145 0 1 2 3 9 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_0 G b0_10))
                                                    · rcases e41 G with r4_11|b4_11
                                                      · rcases e20 G with r2_4|b2_4
                                                        · exact Or.inl (fast9 167568152527905 0 1 5 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                                        · exact Or.inr (fast10 663410213665 0 1 2 4 5 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                                                      · exact Or.inr (fast10 169326241399585 0 1 2 3 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 186107207637025 0 1 8 9 3 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 169841629610785 0 1 2 3 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 169614248019745 0 1 8 9 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169614566774305 0 1 8 9 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 663091447585 0 1 6 4 5 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 662876664865 0 1 3 2 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 289787172385 0 1 8 9 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 169768011191425 0 6 7 2 3 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8) b1_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e25 G with r2_9|b2_9
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 130038734791440 1 3 2 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 163163528167680 2 5 4 10 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_2 G r2_11))
                              · exact Or.inr (fast10 169612694474785 0 1 8 9 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 289214536225 0 1 8 9 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 290606048545 0 1 8 9 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 169325670982945 0 1 7 6 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e29 G with r3_5|b3_5
                  · rcases e43 G with r5_7|b5_7
                    · rcases e26 G with r2_10|b2_10
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 167569309835520 2 3 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 163855270682880 2 3 5 4 10 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_2 G r2_11))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 113902535857185 0 1 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 115965529432320 2 3 5 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10))
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 146744271970560 2 3 5 4 10 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_2 G r2_7))
                                  · exact Or.inr (fast10 290571258145 0 1 8 9 4 5 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 169612654511905 0 1 8 9 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e51 G with r6_11|b6_11
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 165507374588160 2 3 7 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11))
                            · exact Or.inr (fast10 11284859160865 0 1 8 9 4 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 148724667930145 0 1 8 9 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 186230654728225 0 1 7 6 4 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 290574587425 0 1 8 9 3 2 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
                  · exact Or.inr (fast10 290604808225 0 1 8 9 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 169759421265985 0 6 7 1 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169612663017505 0 1 8 9 3 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_687 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (b1_7 : G.blue 1 7) (r5_8 : G.red 5 8) (r9_11 : G.red 9 11) (r5_10 : G.red 5 10) (b0_6 : G.blue 0 6) (b0_3 : G.blue 0 3) (r2_5 : G.red 2 5) (b3_6 : G.blue 3 6) (b4_10 : G.blue 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e27 G with r2_11|b2_11
    · rcases e14 G with r1_6|b1_6
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 123581396689680 1 3 2 5 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
        · rcases e31 G with r3_7|b3_7
          · exact Or.inl (fast9 88250993636880 1 5 8 9 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6))
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 88614896666145 0 1 6 7 11 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) r2_5 r5_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e57 G with r8_11|b8_11
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 95684414472225 0 1 6 7 11 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                · rcases e24 G with r2_8|b2_8
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 87992129029665 0 1 6 7 11 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150655698208545 0 1 6 7 8 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 123581395894800 1 2 5 4 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 88405612446480 1 5 2 3 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                            · exact Or.inr (fast10 169326202292065 0 5 4 6 7 1 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 123164782978320 1 5 4 8 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                        · exact Or.inr (fast10 76594417119265 0 1 3 11 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 130105450102800 1 5 4 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                      · exact Or.inr (fast10 10476298327585 0 1 7 6 3 2 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_0 G b0_4))
                    · exact Or.inr (fast10 185969517548545 0 9 8 2 3 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 149161077256225 0 1 3 7 6 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
      · rcases e57 G with r8_11|b8_11
        · rcases e5 G with r0_7|b0_7
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 88470289646625 0 1 5 2 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 140769974694945 0 1 3 2 5 4 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 r8_11 (r11_7 G r7_11) (r7_0 G r0_7))
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 105577144649505 0 1 5 4 8 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_11 (r11_2 G r2_11) r2_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e19 G with r1_11|b1_11
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 105577010464545 0 1 5 4 8 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 88405865137185 0 1 5 2 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 148870280773665 0 1 5 4 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 53075468746785 0 1 11 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 8247215299105 0 1 7 6 5 4 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 141246713582625 0 1 5 2 3 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                    · exact Or.inr (fast10 57690101750305 0 1 11 10 4 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · rcases e58 G with r9_10|b9_10
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 76308693918480 1 3 2 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 76309499224320 2 3 7 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                · rcases e9 G with r0_11|b0_11
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 165506567918625 0 1 5 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 158909498545185 0 1 5 2 3 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 163099356168225 0 1 5 10 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e45 G with r5_9|b5_9
                          · rcases e25 G with r2_9|b2_9
                            · rcases e43 G with r5_7|b5_7
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 158846231250465 0 1 5 7 6 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 164950487334945 0 1 5 4 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 167568153445665 0 1 4 5 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e47 G with r5_11|b5_11
                                      · rcases e35 G with r3_11|b3_11
                                        · exact Or.inl (fast9 158763469539105 0 1 5 4 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 92877208379425 0 1 4 10 11 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 94560839759905 0 1 4 5 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 580731116065 0 1 7 5 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 161924569761825 0 1 10 9 8 4 5 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) r2_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 3816766592545 0 1 10 4 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 4916284567585 0 1 3 10 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e52 G with r7_8|b7_8
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 158911193882880 2 3 4 5 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_2 G r2_11))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 162209728569600 2 3 10 5 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) r5_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_2 G r2_11))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 113839520612385 0 1 5 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e25 G with r2_9|b2_9
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 150785402077440 2 9 8 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                                  · exact Or.inr (fast10 7259367507745 0 1 7 6 4 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 7259367503905 0 1 7 6 4 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 186230913912865 0 1 6 7 3 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186115546427425 0 1 3 9 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185818915811905 0 2 3 1 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e42 G with r5_6|b5_6
              · rcases e32 G with r3_8|b3_8
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 149078318011425 0 1 5 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 158910373044480 2 3 7 6 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_2 G r2_11))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150658866435105 0 1 5 2 3 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 141244298253345 0 1 5 2 3 8 9 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_0 G r0_4))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 94573442638080 2 3 8 4 11 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_7 G) (r7_2 G r2_7))
                              · rcases e47 G with r5_11|b5_11
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 105568023889185 0 1 8 3 2 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 9278264534305 0 1 6 7 2 3 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 b9_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 113799509350945 0 1 6 4 5 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 5787586304545 0 1 8 9 10 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 113800326257185 0 1 7 6 4 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 7113338624545 0 1 7 6 4 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 8247215299105 0 1 7 6 5 4 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 111630545623585 0 1 6 4 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · rcases e6 G with r0_8|b0_8
      · rcases e42 G with r5_6|b5_6
        · rcases e16 G with r1_8|b1_8
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 130330787853345 0 1 3 2 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
            · rcases e3 G with r0_5|b0_5
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 123735326610465 0 1 5 2 3 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 113903945121825 0 1 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 130430439626785 0 1 7 6 4 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 131942278845985 0 1 7 6 3 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 132229326525985 0 1 8 9 3 2 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 148434947844385 0 1 7 6 5 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
      · rcases e53 G with r7_9|b7_9
        · rcases e42 G with r5_6|b5_6
          · rcases e16 G with r1_8|b1_8
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 151068767158305 0 1 5 4 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e29 G with r3_5|b3_5
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 123735409439760 1 5 3 2 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 111640966083600 1 5 3 2 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_1 G r1_8))
                    · exact Or.inr (fast10 7259367507745 0 1 7 6 4 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 167126646610465 0 1 7 6 3 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
            · exact Or.inr (fast10 132229326525985 0 1 8 9 3 2 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_0 G b0_6))
          · exact Or.inr (fast10 148434947844385 0 1 7 6 5 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 76529992606465 0 3 2 11 10 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
  · rcases e9 G with r0_11|b0_11
    · rcases e50 G with r6_10|b6_10
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 165507725525025 0 1 5 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
        · rcases e17 G with r1_9|b1_9
          · exact Or.inl (fast9 165152352632865 0 1 9 8 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
          · exact Or.inr (fast10 225358223905 0 1 9 8 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 6078251571745 0 1 7 6 10 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_4 G b4_10) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 186260719685665 0 1 7 6 3 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_688 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (_r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (b1_7 : G.blue 1 7) (r5_8 : G.red 5 8) (r9_11 : G.red 9 11) (r5_10 : G.red 5 10) (b0_6 : G.blue 0 6) (b0_3 : G.blue 0 3) (b2_5 : G.blue 2 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · rcases e24 G with r2_8|b2_8
    · rcases e40 G with r4_10|b4_10
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 94597787615265 0 1 6 7 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
        · rcases e52 G with r7_8|b7_8
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 113268229677840 1 3 2 8 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5))
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 92949118451745 0 1 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 129232884989985 0 1 5 4 10 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 111089332549665 0 1 5 4 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_0 G r0_8))
                  · exact Or.inr (fast10 75868040346145 0 1 3 11 10 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
          · exact Or.inr (fast10 361759336225 0 1 7 8 9 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
      · rcases e51 G with r6_11|b6_11
        · rcases e37 G with r4_7|b4_7
          · exact Or.inl (fast9 123735159078945 0 1 5 4 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
          · rcases e48 G with r6_8|b6_8
            · rcases e19 G with r1_11|b1_11
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 57213265016865 0 1 11 10 5 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_0 G r0_8))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 92949370109985 0 1 5 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e9 G with r0_11|b0_11
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 158357712536865 0 1 5 4 2 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 158348870706465 0 1 5 8 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 158349122364705 0 1 5 8 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 161656248533025 0 1 10 5 4 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 443264031265 0 1 7 6 3 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                          · exact Or.inr (fast10 3850879923745 0 1 10 4 5 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 186093156193825 0 1 7 9 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 111631300598305 0 1 7 4 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 129744960299905 0 3 2 5 4 10 11 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11) b1_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 589389133345 0 1 7 4 5 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
        · exact Or.inr (fast10 94558881294625 0 1 7 6 11 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
    · exact Or.inr (fast10 653714106145 0 1 7 6 4 5 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
  · exact Or.inr (fast10 662304032545 0 1 7 6 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_689 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (b1_7 : G.blue 1 7) (r5_8 : G.red 5 8) (r9_11 : G.red 9 11) (b5_10 : G.blue 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · rcases e58 G with r9_10|b9_10
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 130105450954785 0 1 5 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
      · rcases e38 G with r4_8|b4_8
        · rcases e10 G with r1_2|b1_2
          · exact Or.inl (fast9 76308693922320 1 2 3 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
          · rcases e9 G with r0_11|b0_11
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 164948222445345 0 1 5 4 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
              · rcases e52 G with r7_8|b7_8
                · rcases e16 G with r1_8|b1_8
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 113838110495760 1 5 4 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 158902636511265 0 1 5 4 8 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_11 (r11_0 G r0_11))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 167633919148065 0 1 5 4 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 167633985994785 0 1 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 116028544668705 0 1 5 2 3 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_0 G r0_10))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 150656550961185 0 1 5 4 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 589389133345 0 1 7 4 5 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                              · exact Or.inr (fast10 132310939747105 0 1 2 3 9 8 11 10 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 11340703351585 0 1 2 3 9 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 7984520975905 0 1 8 9 3 2 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                · rcases e2 G with r0_4|b0_4
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 88404444905505 0 1 6 7 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 106068516099105 0 1 5 2 3 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                        · exact Or.inr (fast10 361759336225 0 1 7 8 9 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 5126166545185 0 1 2 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 9157685700385 0 1 7 8 9 3 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · rcases e48 G with r6_8|b6_8
              · rcases e53 G with r7_9|b7_9
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 140760946348065 0 1 5 4 8 6 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
                  · exact Or.inr (fast10 185818916791105 0 3 2 1 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186093794701825 0 2 3 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186113927361025 0 2 3 9 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e9 G with r0_11|b0_11
          · rcases e54 G with r7_10|b7_10
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 165289537830945 0 1 5 8 9 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
              · exact Or.inr (fast10 167422295683585 0 2 3 9 8 4 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
            · exact Or.inr (fast10 4978678077985 0 1 7 10 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e22 G with r2_6|b2_6
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 106069931074320 1 3 2 6 7 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5))
              · exact Or.inr (fast10 185818916794945 0 2 3 1 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186186874700545 0 6 2 3 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 8247216282145 0 1 7 6 4 5 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 148434948823585 0 1 7 6 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))

theorem b910_690 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (r7_11 : G.red 7 11) (b1_7 : G.blue 1 7) (r5_8 : G.red 5 8) (b9_11 : G.blue 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e40 G with r4_10|b4_10
  · rcases e21 G with r2_5|b2_5
    · rcases e48 G with r6_8|b6_8
      · rcases e47 G with r5_11|b5_11
        · rcases e1 G with r0_3|b0_3
          · rcases e17 G with r1_9|b1_9
            · exact Or.inl (fast9 5720904210465 0 1 9 8 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 6004367726625 0 1 5 4 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 111052691116065 0 1 5 4 10 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                · rcases e46 G with r5_10|b5_10
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 93013542961185 0 1 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 111091345784865 0 1 5 4 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 95658642020385 0 1 6 7 11 5 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 7715458947105 0 1 5 8 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 150656551952640 2 3 4 5 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                              · exact Or.inr (fast10 76074189363745 0 1 9 11 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 149096367150625 0 1 7 6 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 149053424077345 0 1 7 6 4 5 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_0 G b0_2))
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 113264001818880 2 3 8 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
            · rcases e45 G with r5_9|b5_9
              · rcases e41 G with r4_11|b4_11
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 130041026445345 0 1 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 94590618304545 0 1 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 88615496712225 0 1 5 4 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 95138954092800 2 3 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 10120639576080 1 5 9 8 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_1 G r1_10))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 111091345523745 0 1 5 2 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 150656551952640 2 3 4 5 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 97892626071585 0 1 5 4 11 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 169905484029985 0 1 7 6 4 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 151140771584545 0 1 7 6 3 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                          · exact Or.inr (fast10 149053424115745 0 1 7 6 4 5 10 11 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_0 G b0_3))
                    · exact Or.inr (fast10 113613058617985 0 2 3 8 9 11 10 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10) b1_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 106069385124385 0 1 7 6 4 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 516275149345 0 1 7 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 123695937198625 0 1 7 6 4 5 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · rcases e34 G with r3_10|b3_10
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 129744673723425 0 1 5 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
          · rcases e8 G with r0_10|b0_10
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 150995853115425 0 1 5 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e28 G with r3_4|b3_4
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 129744672998160 1 5 2 3 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 10411004155425 0 1 5 4 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 9896765978145 0 1 5 7 6 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 r4_10 (r10_0 G r0_10))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 8349419983905 0 1 5 2 3 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 10118948746785 0 1 9 8 5 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_4 r4_10 (r10_0 G r0_10))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 150663161336865 0 1 5 2 3 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 133075270129185 0 1 5 4 3 2 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e42 G with r5_6|b5_6
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 133076965597440 2 3 4 5 6 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10))
                                        · exact Or.inr (fast10 151140771891745 0 1 7 6 4 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 580698675745 0 1 7 6 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 95283907658785 0 1 6 2 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e41 G with r4_11|b4_11
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 150635075884065 0 1 5 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 98373544968225 0 1 5 4 11 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 9897624552225 0 1 2 3 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                                      · rcases e47 G with r5_11|b5_11
                                        · rcases e18 G with r1_10|b1_10
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 8349419983905 0 1 5 2 3 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                            · rcases e17 G with r1_9|b1_9
                                              · exact Or.inl (fast9 10118948746785 0 1 9 8 5 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_4 r4_10 (r10_0 G r0_10))
                                              · rcases e1 G with r0_3|b0_3
                                                · exact Or.inl (fast9 96758754742305 0 1 5 4 11 7 6 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_3 G r3_10) (r3_0 G r0_3))
                                                · rcases e54 G with r7_10|b7_10
                                                  · rcases e26 G with r2_10|b2_10
                                                    · rcases e5 G with r0_7|b0_7
                                                      · exact Or.inl (fast9 7699135091745 0 1 5 2 3 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                                      · rcases e58 G with r9_10|b9_10
                                                        · rcases e6 G with r0_8|b0_8
                                                          · exact Or.inl (fast9 8284995474465 0 1 5 2 3 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                          · rcases e45 G with r5_9|b5_9
                                                            · rcases e24 G with r2_8|b2_8
                                                              · exact Or.inl (fast9 10475428664865 0 1 5 4 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                              · rcases e29 G with r3_5|b3_5
                                                                · rcases e3 G with r0_5|b0_5
                                                                  · rcases e16 G with r1_8|b1_8
                                                                    · exact Or.inl (fast9 150645982586145 0 1 8 5 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                                                                    · rcases e23 G with r2_7|b2_7
                                                                      · exact Or.inl (fast9 9897621345825 0 1 5 4 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                                                                      · rcases e42 G with r5_6|b5_6
                                                                        · rcases e11 G with r1_3|b1_3
                                                                          · exact Or.inl (fast9 133043060093985 0 1 3 2 5 4 11 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_10 (r10_0 G r0_10))
                                                                          · rcases e27 G with r2_11|b2_11
                                                                            · exact Or.inl (fast9 115450737345825 0 1 5 3 2 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                                                            · rcases e39 G with r4_9|b4_9
                                                                              · exact Or.inl (fast9 10411004285985 0 1 5 2 3 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                                              · exact Or.inr (fast10 88470572250145 0 1 3 2 11 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                                                                        · rcases e38 G with r4_8|b4_8
                                                                          · exact Or.inl (fast9 10475428795425 0 1 5 2 3 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                                          · exact Or.inr (fast10 655610037025 0 1 2 3 6 5 4 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                                                  · exact Or.inr (fast10 297303373345 0 1 7 9 8 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                                                · exact Or.inr (fast10 663695541025 0 1 2 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                                            · exact Or.inr (fast10 662876660545 0 3 2 1 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                                        · exact Or.inr (fast10 130123164566305 0 1 2 3 9 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                                    · exact Or.inr (fast10 92868081394465 0 1 2 10 11 8 9 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                                                  · exact Or.inr (fast10 149161613738785 0 1 2 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 74240489462305 0 1 10 11 8 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 123514846266145 0 1 2 3 9 8 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                                    · exact Or.inr (fast10 111631367445025 0 1 7 6 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 106133809633825 0 1 7 6 4 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 130395262945825 0 1 6 4 5 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                    · exact Or.inr (fast10 580731116065 0 1 7 5 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · rcases e41 G with r4_11|b4_11
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 98373544968225 0 1 5 4 11 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 62673326737185 0 1 11 7 6 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 297266616865 0 1 7 9 8 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e42 G with r5_6|b5_6
                          · rcases e58 G with r9_10|b9_10
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 98437969477665 0 1 5 4 11 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 53074639493665 0 1 11 9 8 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 57519930645025 0 1 11 10 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 297266616865 0 1 7 9 8 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 94833691105825 0 1 7 9 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 123579966986785 0 1 7 6 8 9 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · rcases e11 G with r1_3|b1_3
              · rcases e20 G with r2_4|b2_4
                · rcases e47 G with r5_11|b5_11
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 74184127422480 1 3 10 11 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5))
                    · rcases e43 G with r5_7|b5_7
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 8349422072865 0 1 3 2 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 129744796726305 0 1 3 2 4 10 11 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_0 G r0_7))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 111052980495120 1 3 2 4 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_1 G r1_6))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 131980056671265 0 1 3 2 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 113902538203920 1 3 2 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 76375265387280 1 3 2 11 10 8 9 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_1 G r1_5))
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 166061745250560 2 3 6 7 5 4 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) r8_11 (r11_2 G r2_11))
                                        · rcases e45 G with r5_9|b5_9
                                          · exact Or.inl (fast9 111630504698640 1 3 2 4 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                                          · rcases e16 G with r1_8|b1_8
                                            · exact Or.inl (fast9 131981666165520 1 3 2 4 5 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                                            · exact Or.inr (fast10 169906020561505 0 2 3 6 7 1 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 113251116917520 1 3 2 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5))
                                      · exact Or.inr (fast10 169841059194145 0 1 7 6 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 169759454820385 0 1 7 6 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 580731116065 0 1 7 5 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 123695937198625 0 1 7 6 4 5 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 169875419264545 0 1 7 6 4 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169906054115905 0 2 3 1 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 132376059484705 0 1 7 6 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · rcases e9 G with r0_11|b0_11
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 163855270674465 0 1 5 4 10 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
        · rcases e28 G with r3_4|b3_4
          · rcases e34 G with r3_10|b3_10
            · rcases e18 G with r1_10|b1_10
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 158331942753825 0 1 5 4 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e6 G with r0_8|b0_8
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 6085972092705 0 1 5 4 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 164336189571105 0 1 5 4 10 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 158765735419905 0 3 4 5 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 163829383456545 0 1 5 4 10 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_7 r7_11 (r11_0 G r0_11))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 163829500895265 0 1 5 4 10 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                              · rcases e57 G with r8_11|b8_11
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 131980053468705 0 1 5 4 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 113251110653985 0 1 5 6 7 11 10 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_0 G r0_3))
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e58 G with r9_10|b9_10
                                        · exact Or.inl (fast9 165442143670305 0 1 5 4 3 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                                        · rcases e2 G with r0_4|b0_4
                                          · rcases e47 G with r5_11|b5_11
                                            · rcases e17 G with r1_9|b1_9
                                              · exact Or.inl (fast9 167349111386145 0 1 9 8 5 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e24 G with r2_8|b2_8
                                                · exact Or.inl (fast9 167155835622945 0 1 5 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e10 G with r1_2|b1_2
                                                  · exact Or.inl (fast9 167155838829345 0 1 2 3 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e46 G with r5_10|b5_10
                                                    · rcases e41 G with r4_11|b4_11
                                                      · rcases e14 G with r1_6|b1_6
                                                        · exact Or.inl (fast9 97892026417185 0 1 6 7 11 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                                                        · rcases e39 G with r4_9|b4_9
                                                          · exact Or.inl (fast9 132310765965345 0 1 5 4 9 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                                          · exact Or.inr (fast10 167607681813025 0 1 7 6 5 4 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                                      · exact Or.inr (fast10 113800326257185 0 1 7 6 4 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 8247216282145 0 1 7 6 4 5 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 123695937198625 0 1 7 6 4 5 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 443331269665 0 1 7 2 3 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 169905517253665 0 1 7 2 3 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 164929012518945 0 1 5 4 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 111631367445025 0 1 7 6 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 297267603745 0 1 7 9 8 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 662304032545 0 1 7 6 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 74036773653025 0 1 10 11 9 8 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
            · exact Or.inr (fast10 132376059484705 0 1 7 6 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 434674104865 0 1 7 6 8 9 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
      · exact Or.inr (fast10 176541214803745 0 1 7 6 4 5 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 b9_11 (b11_0 G b0_11))
  · exact Or.inr (fast10 130293000673825 0 1 7 6 4 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_691 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (r0_11 : G.red 0 11) (r4_8 : G.red 4 8) (r5_9 : G.red 5 9) (r1_10 : G.red 1 10) (r1_7 : G.red 1 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · exact Or.inl (fast9 167156676689985 0 6 7 1 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
  · rcases e42 G with r5_6|b5_6
    · exact Or.inl (fast9 167156710244385 0 1 7 6 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e26 G with r2_10|b2_10
      · rcases e30 G with r3_6|b3_6
        · exact Or.inl (fast9 5517290468880 1 5 4 8 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7))
        · rcases e28 G with r3_4|b3_4
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 10171075426320 1 7 6 9 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_1 G r1_10))
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 166060618962465 0 1 5 4 3 2 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 3878365320225 0 1 10 2 3 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · exact Or.inr (fast10 105851493364225 0 2 3 9 8 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · rcases e58 G with r9_10|b9_10
            · rcases e57 G with r8_11|b8_11
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 165443012658465 0 1 7 6 2 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 165442945565985 0 1 7 3 2 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 158708510687265 0 1 7 6 9 5 4 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_11 (r11_0 G r0_11))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 8130376538145 0 1 5 4 8 9 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 130041278234640 1 4 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 166060619945505 0 1 4 5 3 2 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 165270345975585 0 1 4 5 9 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 6086848806945 0 1 7 6 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 167624795553825 0 1 7 8 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 148816326231585 0 1 4 5 9 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 130470457319680 2 3 4 5 6 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_2 G b2_9))
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 163243123606305 0 1 2 10 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 167568959864865 0 1 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                        · exact Or.inr (fast10 663443882785 0 1 2 3 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 130403936776705 0 2 3 4 5 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_0 G b0_8))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 167624795553825 0 1 7 8 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 581519514145 0 1 4 5 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 167624795553825 0 1 7 8 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 113474555879680 2 3 9 8 7 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_2 G b2_6))
              · rcases e12 G with r1_4|b1_4
                · rcases e3 G with r0_5|b0_5
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 6628016915745 0 1 7 6 2 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 6627949823265 0 1 7 3 2 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                      · rcases e17 G with r1_9|b1_9
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 94588947136545 0 1 7 6 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 8065953011745 0 1 4 5 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                            · rcases e7 G with r0_9|b0_9
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 9436046583585 0 1 5 4 8 3 2 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 8349420836385 0 1 4 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 167488426016865 0 5 4 8 9 1 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9) r1_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 167486546970465 0 5 4 8 9 1 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9) r1_2 r2_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 132313346229025 0 1 2 3 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 141465323057665 0 2 3 4 5 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 88185997138465 0 1 9 8 11 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 105851493364225 0 2 3 9 8 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 106134346373665 0 1 4 6 7 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · rcases e24 G with r2_8|b2_8
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 167495139002145 0 1 4 5 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_0 G r0_11))
                · exact Or.inr (fast10 113800862997025 0 1 4 6 7 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 132604519194880 2 3 4 5 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
      · rcases e39 G with r4_9|b4_9
        · rcases e48 G with r6_8|b6_8
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 167157278310465 0 4 5 1 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 167629151404065 0 1 7 6 8 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) r4_9 r9_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 111327575683585 0 2 3 9 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
          · rcases e11 G with r1_3|b1_3
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 167568958881825 0 1 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 169550368088320 2 3 9 8 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_2 G b2_10))
            · exact Or.inr (fast10 150931425475105 0 1 3 9 8 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
        · rcases e32 G with r3_8|b3_8
          · rcases e3 G with r0_5|b0_5
            · rcases e12 G with r1_4|b1_4
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 158699046008865 0 1 4 5 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 94588947136545 0 1 7 6 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 30947173665 0 1 7 6 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 167147250008865 0 1 2 3 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 167495139029025 0 1 4 5 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 167277172752465 0 9 8 7 1 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 76384282108705 0 1 2 11 10 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 111737995608865 0 1 2 3 10 11 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 148711537979905 0 2 3 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 148711531566625 0 1 4 9 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 148711533663745 0 5 4 9 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 169614825038080 2 3 8 9 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))

theorem b910_692 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (r0_11 : G.red 0 11) (r4_8 : G.red 4 8) (r5_9 : G.red 5 9) (r1_10 : G.red 1 10) (b1_7 : G.blue 1 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · rcases e27 G with r2_11|b2_11
    · exact Or.inl (fast9 161645395802145 0 1 10 8 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
    · rcases e48 G with r6_8|b6_8
      · rcases e5 G with r0_7|b0_7
        · exact Or.inl (fast9 167143541112945 0 7 6 8 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e54 G with r7_10|b7_10
          · exact Or.inl (fast9 167149225377825 0 1 5 4 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e57 G with r8_11|b8_11
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 161662575793185 0 1 10 2 3 5 4 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_8 r8_11 (r11_0 G r0_11))
              · rcases e3 G with r0_5|b0_5
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 158365765354785 0 1 5 3 2 7 6 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 r8_11 (r11_0 G r0_11))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 158845074888225 0 1 4 5 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 158365766602785 0 1 4 5 3 7 6 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_8 r8_11 (r11_0 G r0_11))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 158364155991585 0 1 4 5 3 2 6 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 r6_8 r8_11 (r11_0 G r0_11))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 167155838702625 0 1 4 2 3 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 158709363965985 0 1 4 5 9 7 6 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_11 (r11_0 G r0_11))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 167486551191585 0 1 4 8 9 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e47 G with r5_11|b5_11
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 158837646753825 0 1 4 7 6 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 167157279424545 0 1 4 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e14 G with r1_6|b1_6
                                            · exact Or.inl (fast9 167422223122545 0 5 4 9 8 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                                            · exact Or.inr (fast10 131943061821985 0 1 6 4 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 131942274406945 0 1 7 6 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                  · rcases e16 G with r1_8|b1_8
                                    · rcases e46 G with r5_10|b5_10
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 167152702390305 0 1 4 7 6 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 167155836605985 0 1 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e47 G with r5_11|b5_11
                                            · rcases e43 G with r5_7|b5_7
                                              · exact Or.inl (fast9 167157279424545 0 1 4 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e19 G with r1_11|b1_11
                                                · rcases e10 G with r1_2|b1_2
                                                  · exact Or.inl (fast9 167155837846305 0 1 2 3 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e8 G with r0_10|b0_10
                                                    · rcases e14 G with r1_6|b1_6
                                                      · rcases e52 G with r7_8|b7_8
                                                        · exact Or.inl (fast9 167148374065185 0 1 6 7 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                                        · rcases e30 G with r3_6|b3_6
                                                          · exact Or.inl (fast9 167155937267745 0 1 4 5 3 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                                          · rcases e4 G with r0_6|b0_6
                                                            · exact Or.inl (fast9 167568188112945 0 6 1 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_1 G r1_6) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                                            · exact Or.inr (fast10 371423003425 0 1 2 3 9 8 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                                                      · rcases e1 G with r0_3|b0_3
                                                        · rcases e34 G with r3_10|b3_10
                                                          · exact Or.inl (fast9 132310766948385 0 1 4 5 9 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                                          · exact Or.inr (fast10 131943061821985 0 1 6 4 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                                        · exact Or.inr (fast10 517062568225 0 1 6 4 5 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                                    · exact Or.inr (fast10 169670543295265 0 1 2 3 9 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                                · exact Or.inr (fast10 57658335323425 0 1 11 10 2 3 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_0 G b0_7))
                                            · exact Or.inr (fast10 92909544643105 0 1 7 10 11 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 76416870226465 0 1 7 11 10 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 167415510272545 0 1 8 9 4 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                            · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e7 G with r0_9|b0_9
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 167157278441505 0 1 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 167568152216865 0 1 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 158909500637985 0 1 2 3 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 158902888169505 0 1 5 4 8 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 158909498541345 0 1 5 3 2 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                      · rcases e52 G with r7_8|b7_8
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 654817903905 0 1 5 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 149079727276065 0 1 5 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                            · rcases e34 G with r3_10|b3_10
                                              · exact Or.inl (fast9 162208035520545 0 1 10 3 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                              · exact Or.inr (fast10 167128540083745 0 1 4 5 6 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                        · rcases e47 G with r5_11|b5_11
                                          · rcases e46 G with r5_10|b5_10
                                            · rcases e43 G with r5_7|b5_7
                                              · exact Or.inl (fast9 149079475617825 0 1 5 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                              · rcases e40 G with r4_10|b4_10
                                                · rcases e24 G with r2_8|b2_8
                                                  · exact Or.inl (fast9 167151540847905 0 1 5 3 2 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e51 G with r6_11|b6_11
                                                    · exact Or.inl (fast9 111703630282785 0 1 5 4 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_0 G r0_9))
                                                    · exact Or.inr (fast10 169549612130560 2 3 9 8 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10))
                                                · exact Or.inr (fast10 92950071834145 0 1 4 10 11 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 6088657434145 0 1 4 5 10 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 88552029517345 0 1 4 5 11 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 7259904247585 0 1 4 6 7 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 130293537413665 0 1 4 6 7 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 130430976366625 0 1 4 6 7 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 10332085123105 0 1 4 5 8 9 3 2 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_0 G b0_7))
                · rcases e7 G with r0_9|b0_9
                  · rcases e39 G with r4_9|b4_9
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 167568153587745 0 1 3 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 111052698760225 0 1 3 2 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 92909548959265 0 1 7 10 11 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 130430978463745 0 5 4 6 7 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
            · rcases e2 G with r0_4|b0_4
              · rcases e21 G with r2_5|b2_5
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 113284061156385 0 1 5 2 3 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_0 G r0_4))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 167495255457825 0 1 5 4 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 111631367445025 0 1 7 6 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 141180742769185 0 1 7 6 4 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 94783362638080 2 3 9 8 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
              · exact Or.inr (fast10 113548349551105 0 2 3 9 8 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
      · rcases e34 G with r3_10|b3_10
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 167486551191585 0 1 4 8 9 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e43 G with r5_7|b5_7
            · rcases e58 G with r9_10|b9_10
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 3597193838625 0 1 10 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e26 G with r2_10|b2_10
                  · rcases e47 G with r5_11|b5_11
                    · rcases e6 G with r0_8|b0_8
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 167155837846305 0 1 2 3 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 167568152216865 0 1 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 8835877070625 0 1 6 7 5 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 167569309827105 0 1 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 165442143405345 0 1 5 3 2 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 106134346373665 0 1 4 6 7 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 106215950747425 0 1 4 6 7 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 88549512934945 0 1 4 5 11 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                  · exact Or.inr (fast10 76455685944865 0 1 7 11 10 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
              · exact Or.inr (fast10 113800862997025 0 1 4 6 7 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 581267855905 0 1 4 5 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 167560431565345 0 1 7 6 8 9 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
  · rcases e24 G with r2_8|b2_8
    · rcases e50 G with r6_10|b6_10
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 167142953919345 0 3 2 8 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e58 G with r9_10|b9_10
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 9914800104720 1 5 4 8 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_1 G r1_10))
            · rcases e57 G with r8_11|b8_11
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 8132926636065 0 1 5 4 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 166062061781025 0 1 5 4 7 6 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 158909498414625 0 1 5 4 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 165507725525025 0 1 5 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 158900912796705 0 1 3 2 8 4 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_11 (r11_0 G r0_11))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 167151658075425 0 1 5 4 2 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 162208130552865 0 1 10 2 3 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 162209472709665 0 1 10 2 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 164407056533025 0 1 5 4 10 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 167624040579105 0 1 6 8 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                        · exact Or.inr (fast10 94559132949025 0 1 6 7 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 150635077253665 0 1 3 5 4 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                          · exact Or.inr (fast10 580731116065 0 1 7 5 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 167147245696545 0 1 5 4 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 163243173937185 0 1 6 10 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 130293000673825 0 1 7 6 4 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 167148973719585 0 1 5 4 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 132376311142945 0 1 6 7 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · rcases e17 G with r1_9|b1_9
                · rcases e40 G with r4_10|b4_10
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 163853005784865 0 1 5 4 10 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 167357700179745 0 1 9 5 4 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 150633972070945 0 1 7 6 4 5 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                  · exact Or.inr (fast10 130396079890465 0 1 7 6 4 10 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                · exact Or.inr (fast10 88186006577185 0 1 9 8 11 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
          · rcases e41 G with r4_11|b4_11
            · rcases e6 G with r0_8|b0_8
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 3750923599905 0 1 10 6 7 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 162062075953185 0 1 10 6 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 297267599905 0 1 7 9 8 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 132604518211585 0 3 5 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 113800326257185 0 1 7 6 4 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 75867217173025 0 1 7 11 10 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 589289585185 0 1 7 6 4 5 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))

theorem b910_693 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (r0_11 : G.red 0 11) (r4_8 : G.red 4 8) (r5_9 : G.red 5 9) (b1_10 : G.blue 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · rcases e48 G with r6_8|b6_8
    · rcases e39 G with r4_9|b4_9
      · rcases e10 G with r1_2|b1_2
        · exact Or.inl (fast9 167155837846305 0 1 2 3 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e54 G with r7_10|b7_10
          · exact Or.inl (fast9 167149225377825 0 1 5 4 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e3 G with r0_5|b0_5
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 167155835749665 0 1 5 3 2 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 167432156086305 0 1 5 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e7 G with r0_9|b0_9
                  · rcases e16 G with r1_8|b1_8
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 167138657855265 0 1 8 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 113902535853345 0 1 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 167148122406945 0 1 7 6 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e44 G with r5_8|b5_8
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 167157278441505 0 1 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 36091544865 0 1 5 3 2 7 6 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_0 G r0_4))
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 167568152216865 0 1 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 579925001505 0 1 5 3 2 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                        · rcases e41 G with r4_11|b4_11
                                          · rcases e31 G with r3_7|b3_7
                                            · exact Or.inl (fast9 581267177505 0 1 5 3 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                            · rcases e43 G with r5_7|b5_7
                                              · exact Or.inl (fast9 158837641838625 0 1 5 7 6 8 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_0 G r0_11))
                                              · rcases e6 G with r0_8|b0_8
                                                · rcases e5 G with r0_7|b0_7
                                                  · exact Or.inl (fast9 94590618304545 0 1 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                  · rcases e57 G with r8_11|b8_11
                                                    · rcases e24 G with r2_8|b2_8
                                                      · exact Or.inl (fast9 158836484228385 0 1 5 3 2 8 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_0 G r0_11))
                                                      · rcases e30 G with r3_6|b3_6
                                                        · rcases e34 G with r3_10|b3_10
                                                          · exact Or.inl (fast9 111703513055265 0 1 5 3 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
                                                          · rcases e51 G with r6_11|b6_11
                                                            · exact Or.inl (fast9 113902619738145 0 1 5 3 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                            · exact Or.inr (fast10 111053486179105 0 1 2 3 10 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
                                                        · exact Or.inr (fast10 73670090843425 0 1 10 11 2 3 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
                                                    · exact Or.inr (fast10 74103765075745 0 1 10 11 8 9 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) b5_7 (b7_0 G b0_7))
                                                · exact Or.inr (fast10 662335489825 0 1 7 5 4 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 74219014953505 0 1 10 11 4 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 74150614557985 0 1 10 11 2 3 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                              · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 3850274970145 0 1 10 5 4 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 169541804377360 1 8 9 3 2 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 74355917166625 0 1 10 11 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_0 G b0_9))
            · rcases e59 G with r9_11|b9_11
              · rcases e52 G with r7_8|b7_8
                · rcases e58 G with r9_10|b9_10
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 158909598811425 0 1 5 3 2 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 158910940987425 0 1 5 3 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 73668766557985 0 1 10 11 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 6942691509025 0 1 2 3 9 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 371391546145 0 1 2 3 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 105898738008865 0 1 2 3 9 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 74218478213665 0 1 10 11 7 6 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 74248542525985 0 1 10 11 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 73668730788385 0 1 10 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_694 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (r0_11 : G.red 0 11) (r4_8 : G.red 4 8) (b5_9 : G.blue 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e26 G with r2_10|b2_10
  · rcases e15 G with r1_7|b1_7
    · rcases e8 G with r0_10|b0_10
      · rcases e30 G with r3_6|b3_6
        · exact Or.inl (fast9 5517290468880 1 5 4 8 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7))
        · rcases e19 G with r1_11|b1_11
          · rcases e49 G with r6_9|b6_9
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 10329517197345 0 1 5 4 8 9 6 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) r2_10 (r10_0 G r0_10))
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 167147245692705 0 1 5 4 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 167496007483425 0 1 7 6 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 148724421894400 2 3 8 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
            · rcases e28 G with r3_4|b3_4
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 10411004155425 0 1 5 4 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 9917952325665 0 1 7 6 8 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_0 G r0_10))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 10192763123745 0 1 7 9 8 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_0 G r0_10))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 162208030282785 0 1 10 2 3 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_4 r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 9930837288225 0 1 7 6 2 3 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 r4_8 r8_10 (r10_0 G r0_10))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 167156637914145 0 1 7 2 3 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 167142950790945 0 1 5 8 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 167142949611345 0 5 4 8 1 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_1 G r1_8) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 298909645345 0 1 3 9 8 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                              · rcases e29 G with r3_5|b3_5
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 167632577052705 0 1 5 3 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_4 r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 113813747702305 0 1 8 6 7 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 289214536225 0 1 8 9 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 166060618962465 0 1 5 4 3 2 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 105851493364225 0 2 3 9 8 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 74287206042145 0 1 10 11 7 6 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_0 G b0_2))
              · rcases e6 G with r0_8|b0_8
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 167156710244385 0 1 7 6 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 57213267240225 0 1 11 10 2 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 164948222445345 0 1 5 4 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 10476269731905 0 6 7 1 5 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e57 G with r8_11|b8_11
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 165443012658465 0 1 7 6 2 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                                  · rcases e31 G with r3_7|b3_7
                                    · exact Or.inl (fast9 165442945565985 0 1 7 3 2 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                                    · rcases e40 G with r4_10|b4_10
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 150643415384145 0 8 4 5 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e1 G with r0_3|b0_3
                                          · exact Or.inl (fast9 8130376538145 0 1 5 4 8 9 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                          · rcases e48 G with r6_8|b6_8
                                            · exact Or.inl (fast9 167135488180305 0 8 6 7 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e34 G with r3_10|b3_10
                                              · rcases e20 G with r2_4|b2_4
                                                · exact Or.inl (fast9 166060618966305 0 1 5 4 2 3 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                                                · rcases e10 G with r1_2|b1_2
                                                  · exact Or.inl (fast9 167134361777745 0 8 4 5 1 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                  · exact Or.inr (fast10 444937315105 0 1 2 4 5 9 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                              · rcases e12 G with r1_4|b1_4
                                                · rcases e17 G with r1_9|b1_9
                                                  · rcases e2 G with r0_4|b0_4
                                                    · rcases e21 G with r2_5|b2_5
                                                      · exact Or.inl (fast9 165442144634145 0 1 4 5 2 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                                                      · rcases e11 G with r1_3|b1_3
                                                        · exact Or.inl (fast9 8284995212865 0 4 5 1 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                        · exact Or.inr (fast10 92360714762785 0 1 3 10 11 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 92938908086785 0 2 3 10 11 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 148642816417825 0 1 9 5 4 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 129744674970145 0 1 4 5 3 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 148711536996865 0 2 3 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 141182459195905 0 2 3 4 5 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 141027840520225 0 1 8 9 5 4 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e24 G with r2_8|b2_8
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 95211707434785 0 1 7 6 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e14 G with r1_6|b1_6
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 167156956288545 0 1 6 7 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 95210838296385 0 4 5 1 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 113800872866305 0 2 3 6 7 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 95040168827425 0 1 6 7 11 10 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 132604519194880 2 3 4 5 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                          · exact Or.inr (fast10 151322273001985 0 2 3 4 5 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                    · exact Or.inr (fast10 73668729805345 0 1 10 11 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · rcases e58 G with r9_10|b9_10
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 164948222445345 0 1 5 4 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 71031620841985 0 2 3 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 132604515070465 0 2 3 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 53327479347745 0 1 11 7 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 169601939157505 0 2 3 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e32 G with r3_8|b3_8
      · exact Or.inl (fast9 167147245692705 0 1 5 4 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
      · exact Or.inr (fast10 516275149345 0 1 7 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · rcases e15 G with r1_7|b1_7
    · rcases e32 G with r3_8|b3_8
      · rcases e17 G with r1_9|b1_9
        · rcases e8 G with r0_10|b0_10
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 167156710244385 0 1 7 6 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 150654571276065 0 1 5 4 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e2 G with r0_4|b0_4
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 150922583998545 0 4 8 9 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 167148973719585 0 1 5 4 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 94590366515265 0 4 5 1 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 167151540851745 0 1 5 2 3 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 167143759368225 0 1 7 8 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e16 G with r1_8|b1_8
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 167496007483425 0 1 7 6 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 167277171769425 0 9 8 7 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e12 G with r1_4|b1_4
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 167155835495745 0 4 5 1 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                          · exact Or.inr (fast10 93047909516065 0 1 2 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                                        · exact Or.inr (fast10 130431869715745 0 1 4 5 2 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 148724416271905 0 1 8 9 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 148711536996865 0 2 3 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 53327479347745 0 1 11 7 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e28 G with r3_4|b3_4
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 9930837288225 0 1 7 6 2 3 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 r4_8 r8_10 (r10_0 G r0_10))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 167349113475105 0 1 9 8 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 186042255089920 2 3 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
                        · exact Or.inr (fast10 169696175530240 2 3 4 5 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10))
                      · exact Or.inr (fast10 186042254106880 2 3 9 8 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11))
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 167156676689985 0 6 7 1 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 148711534646785 0 4 5 9 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 169601939157505 0 2 3 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 150841235671585 0 1 9 5 4 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
      · exact Or.inr (fast10 169614824055040 2 3 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
    · rcases e32 G with r3_8|b3_8
      · rcases e51 G with r6_11|b6_11
        · rcases e8 G with r0_10|b0_10
          · rcases e44 G with r5_8|b5_8
            · rcases e40 G with r4_10|b4_10
              · rcases e19 G with r1_11|b1_11
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 158765482770465 0 1 5 4 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 158348870702625 0 1 5 8 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 113289513664545 0 1 5 7 6 11 10 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_0 G r0_8))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 167157278441505 0 1 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 158353165934625 0 1 5 4 8 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 150654688714785 0 1 5 4 8 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 150656299302945 0 1 5 4 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 361723566625 0 1 7 8 9 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 580731116065 0 1 7 5 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 74330155713025 0 2 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 53327479347745 0 1 11 7 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 76416871209505 0 1 7 11 10 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 11477031684385 0 1 7 6 4 5 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_0 G b0_10))
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (fast9 167155835626785 0 1 5 4 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e6 G with r0_8|b0_8
            · rcases e16 G with r1_8|b1_8
              · rcases e40 G with r4_10|b4_10
                · rcases e29 G with r3_5|b3_5
                  · rcases e7 G with r0_9|b0_9
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 113288356054305 0 1 5 3 2 11 10 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_0 G r0_8))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e18 G with r1_10|b1_10
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 167568152216865 0 1 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e2 G with r0_4|b0_4
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 36091544865 0 1 5 3 2 7 6 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_0 G r0_4))
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 167149225132065 0 1 5 3 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 167349112492065 0 1 9 8 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 167333910088225 0 1 9 5 4 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                              · exact Or.inr (fast10 88511568573985 0 1 7 6 11 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 74217126533665 0 1 10 11 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 57827446321185 0 1 11 10 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 53327479347745 0 1 11 7 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 95246077134625 0 1 7 6 11 10 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) b5_9 (b9_0 G b0_9))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e58 G with r9_10|b9_10
                      · rcases e7 G with r0_9|b0_9
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 167152698458145 0 1 5 7 6 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 167151540851745 0 1 5 2 3 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e17 G with r1_9|b1_9
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 167152949686305 0 1 5 6 7 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 167413536989265 0 3 8 9 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_8 (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 131942305868065 0 1 7 5 4 6 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 150841235671585 0 1 9 5 4 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                · exact Or.inr (fast10 169549612130560 2 3 9 8 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10))
                            · exact Or.inr (fast10 131942305864225 0 1 7 5 4 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 95246076643105 0 1 7 6 11 10 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 b5_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 95039917169185 0 1 7 6 11 10 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 434673121825 0 1 7 6 8 9 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                · exact Or.inr (fast10 76416871209505 0 1 7 11 10 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 150920978893345 0 1 8 9 5 4 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
            · exact Or.inr (fast10 95220297402145 0 1 7 6 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 516275149345 0 1 7 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_695 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (r0_11 : G.red 0 11) (b4_8 : G.blue 4 8) (r5_7 : G.red 5 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e26 G with r2_10|b2_10
  · rcases e19 G with r1_11|b1_11
    · rcases e30 G with r3_6|b3_6
      · exact Or.inl (fast9 167126928221985 0 1 5 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e15 G with r1_7|b1_7
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 167568958881825 0 1 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e3 G with r0_5|b0_5
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 167569309827105 0 1 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e12 G with r1_4|b1_4
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 167157279424545 0 1 4 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 167126577276705 0 1 7 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e17 G with r1_9|b1_9
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 167127214655265 0 1 4 5 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 167127114016545 0 1 4 5 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 167155836609825 0 1 4 5 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 5723202258465 0 1 9 8 10 2 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) r2_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                                    · rcases e46 G with r5_10|b5_10
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 164052590395425 0 1 9 8 10 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                        · rcases e35 G with r3_11|b3_11
                                          · exact Or.inl (fast9 164050577164065 0 1 9 8 10 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                                          · rcases e14 G with r1_6|b1_6
                                            · exact Or.inl (fast9 167569023565905 0 5 7 6 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_7 (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e41 G with r4_11|b4_11
                                              · exact Or.inl (fast9 164050578703905 0 1 9 8 10 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) r2_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                                              · exact Or.inr (fast10 88541875313185 0 1 6 7 11 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 148453839942145 0 2 3 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 169760847573505 0 2 3 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 167569023565905 0 5 7 6 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_7 (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 443515689505 0 1 6 7 3 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                · exact Or.inr (fast10 169760847573505 0 2 3 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e34 G with r3_10|b3_10
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 167127214655265 0 1 4 5 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 167127114016545 0 1 4 5 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e44 G with r5_8|b5_8
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 167568153445665 0 1 4 5 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e53 G with r7_9|b7_9
                                        · exact Or.inl (fast9 167569495621665 0 1 4 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e8 G with r0_10|b0_10
                                          · rcases e4 G with r0_6|b0_6
                                            · exact Or.inl (fast9 75868608333345 0 1 4 11 10 2 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_2 G r2_10) r2_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                                            · rcases e46 G with r5_10|b5_10
                                              · rcases e32 G with r3_8|b3_8
                                                · exact Or.inl (fast9 167155836609825 0 1 4 5 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e58 G with r9_10|b9_10
                                                  · rcases e51 G with r6_11|b6_11
                                                    · exact Or.inl (fast9 97857415022625 0 1 7 6 11 4 5 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_10 (r10_0 G r0_10))
                                                    · rcases e35 G with r3_11|b3_11
                                                      · exact Or.inl (fast9 166460051914785 0 1 4 5 8 9 10 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_3 G r3_10) r3_11 (r11_0 G r0_11))
                                                      · exact Or.inr (fast10 140962806733345 0 1 9 8 4 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 92566863780385 0 1 9 10 11 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 148642818506785 0 1 9 3 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 169533214446625 0 1 9 2 3 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 234198702625 0 1 9 4 5 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 225042790945 0 1 9 8 6 7 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                            · exact Or.inr (fast10 132149248563745 0 1 9 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 105778468198945 0 1 9 8 4 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 74218478213665 0 1 10 11 7 6 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · rcases e59 G with r9_11|b9_11
                  · rcases e34 G with r3_10|b3_10
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 167126928225825 0 1 5 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 165507374579745 0 1 7 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 92910460836385 0 1 4 10 11 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 132217967974945 0 1 4 9 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 105915907021345 0 1 4 8 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · rcases e59 G with r9_11|b9_11
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 165507374579745 0 1 7 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                · rcases e6 G with r0_8|b0_8
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 167569309827105 0 1 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 132217978827265 0 2 3 9 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 113912532447745 0 2 3 6 7 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 106069932716545 0 2 3 6 7 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
        · rcases e59 G with r9_11|b9_11
          · rcases e40 G with r4_10|b4_10
            · rcases e21 G with r2_5|b2_5
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 163307543815440 1 5 4 10 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_1 G r1_11))
                · rcases e45 G with r5_9|b5_9
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 60748023109665 0 1 11 9 5 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 57610702159905 0 1 11 10 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 167569278369825 0 1 6 7 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 167568154309665 0 1 3 2 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 151141059919905 0 1 5 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 165506567918625 0 1 5 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 167568153445665 0 1 4 5 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 131960269937185 0 1 4 8 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 93013539830305 0 1 3 10 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                              · exact Or.inr (fast10 169623408750625 0 1 3 9 8 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 94597786673185 0 1 6 7 11 10 5 4 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_0 G b0_3))
                  · exact Or.inr (fast10 516275149345 0 1 7 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 443264031265 0 1 7 6 3 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
            · exact Or.inr (fast10 76446928640545 0 1 7 11 10 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e29 G with r3_5|b3_5
            · rcases e12 G with r1_4|b1_4
              · rcases e44 G with r5_8|b5_8
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 167559563511585 0 1 4 5 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e8 G with r0_10|b0_10
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 9897303570465 0 1 4 5 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 167568237330465 0 1 4 5 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 10412699615265 0 1 4 5 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 164948223428385 0 1 4 5 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 141245167278625 0 1 7 6 4 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 169623408751105 0 2 3 9 8 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 580698675745 0 1 7 6 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 105915907021345 0 1 4 8 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 70738925558305 0 1 7 11 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 53357536778785 0 1 11 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · rcases e17 G with r1_9|b1_9
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 167568992108625 0 6 7 5 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) (r5_1 G r1_5) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e2 G with r0_4|b0_4
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 167569226072145 0 4 5 7 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_1 G r1_7) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e48 G with r6_8|b6_8
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57198068170785 0 1 11 10 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 53357536778785 0 1 11 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 76455685944865 0 1 7 11 10 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
        · exact Or.inr (fast10 148724416402945 0 4 8 9 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 150858411346465 0 1 9 8 4 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))

theorem b910_696 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (r0_11 : G.red 0 11) (b4_8 : G.blue 4 8) (b5_7 : G.blue 5 7) (r0_10 : G.red 0 10) (_r1_11 : G.red 1 11) (r1_6 : G.red 1 6) (r2_10 : G.red 2 10) (r4_9 : G.red 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · exact Or.inl (fast9 10264975276065 0 1 5 4 9 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
  · rcases e18 G with r1_10|b1_10
    · rcases e29 G with r3_5|b3_5
      · rcases e53 G with r7_9|b7_9
        · exact Or.inl (fast9 6006664868880 1 5 3 2 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 10170539538465 0 1 6 9 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_0 G r0_10))
          · rcases e12 G with r1_4|b1_4
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 166395626391585 0 1 5 4 9 8 10 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10) r2_11 (r11_0 G r0_11))
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 10183374108705 0 1 8 9 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_0 G r0_10))
                · exact Or.inr (fast10 564374313505 0 1 8 4 5 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 516843346465 0 1 4 5 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · rcases e15 G with r1_7|b1_7
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 167568187129905 0 6 1 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_1 G r1_6) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e59 G with r9_11|b9_11
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 165506615100705 0 1 6 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
              · rcases e46 G with r5_10|b5_10
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 165507370075425 0 1 7 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 10330529267745 0 1 6 7 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 167486602739745 0 1 6 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 167568149398305 0 1 2 3 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 163161521455905 0 1 2 10 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 141036432536065 0 2 3 9 8 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 371959743265 0 1 2 3 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 148453839942145 0 2 3 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 141246882722305 0 2 3 5 4 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · rcases e49 G with r6_9|b6_9
          · rcases e59 G with r9_11|b9_11
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 162179693171745 0 1 10 2 3 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) r6_9 r9_11 (r11_0 G r0_11))
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 10241185155105 0 1 5 4 9 6 7 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) r2_10 (r10_0 G r0_10))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 10239306135585 0 1 5 4 9 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_0 G r0_10))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 10412446973985 0 1 5 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 10275544891425 0 1 5 4 9 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_0 G r0_10))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 76375661740065 0 1 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 167495138019105 0 1 5 4 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 589289585185 0 1 7 6 4 5 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                        · exact Or.inr (fast10 70949375744545 0 1 7 11 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 75867248630305 0 1 7 11 10 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 70738925558305 0 1 7 11 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 516306606625 0 1 7 5 4 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 73702987766305 0 1 10 11 7 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_697 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (r0_11 : G.red 0 11) (b4_8 : G.blue 4 8) (b5_7 : G.blue 5 7) (r0_10 : G.red 0 10) (r1_11 : G.red 1 11) (r1_6 : G.red 1 6) (r2_10 : G.red 2 10) (b4_9 : G.blue 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · rcases e35 G with r3_11|b3_11
    · rcases e53 G with r7_9|b7_9
      · exact Or.inl (fast9 165223935805200 1 6 7 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_1 G r1_11))
      · rcases e49 G with r6_9|b6_9
        · exact Or.inl (fast9 165223147276065 0 1 6 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
        · rcases e12 G with r1_4|b1_4
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 165223100090145 0 1 5 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
            · rcases e46 G with r5_10|b5_10
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 163161515788065 0 1 5 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                · rcases e15 G with r1_7|b1_7
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 92361530173200 1 4 5 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 92361278514960 1 4 5 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_1 G r1_6))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 164927902025505 0 1 4 7 6 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 162727776913185 0 1 6 10 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 163828111279905 0 1 7 6 10 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                                · rcases e16 G with r1_8|b1_8
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 163853006767905 0 1 4 5 10 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                                    · rcases e58 G with r9_10|b9_10
                                      · rcases e52 G with r7_8|b7_8
                                        · exact Or.inl (fast9 166461171597345 0 1 6 7 8 9 10 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_3 G r3_10) r3_11 (r11_0 G r0_11))
                                        · rcases e11 G with r1_3|b1_3
                                          · rcases e44 G with r5_8|b5_8
                                            · exact Or.inl (fast9 166460051914785 0 1 4 5 8 9 10 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_3 G r3_10) r3_11 (r11_0 G r0_11))
                                            · rcases e40 G with r4_10|b4_10
                                              · rcases e31 G with r3_7|b3_7
                                                · exact Or.inl (fast9 163829216673825 0 1 4 5 10 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_0 G r0_11))
                                                · rcases e17 G with r1_9|b1_9
                                                  · rcases e42 G with r5_6|b5_6
                                                    · exact Or.inl (fast9 164926832477985 0 1 4 5 6 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                    · rcases e10 G with r1_2|b1_2
                                                      · rcases e48 G with r6_8|b6_8
                                                        · exact Or.inl (fast9 165287571785505 0 1 6 8 9 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                        · rcases e57 G with r8_11|b8_11
                                                          · exact Or.inl (fast9 78499127243280 1 2 3 11 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5))
                                                          · rcases e54 G with r7_10|b7_10
                                                            · rcases e59 G with r9_11|b9_11
                                                              · exact Or.inl (fast9 78434702733840 1 2 3 11 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5))
                                                              · rcases e41 G with r4_11|b4_11
                                                                · exact Or.inl (fast9 78067882340880 1 2 3 11 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                                                                · rcases e3 G with r0_5|b0_5
                                                                  · rcases e28 G with r3_4|b3_4
                                                                    · exact Or.inl (fast9 5498692204065 0 1 6 7 10 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                                                                    · rcases e4 G with r0_6|b0_6
                                                                      · exact Or.inl (fast9 113251998258225 0 5 1 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_1 G r1_5) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                                      · exact Or.inr (fast10 141246883705345 0 2 3 4 5 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                                                  · exact Or.inr (fast10 141245463212545 0 2 3 7 6 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                            · exact Or.inr (fast10 92866765922560 2 3 7 10 11 8 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_2 G b2_6))
                                                      · rcases e6 G with r0_8|b0_8
                                                        · rcases e2 G with r0_4|b0_4
                                                          · exact Or.inl (fast9 8284995212865 0 4 5 1 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                          · exact Or.inr (fast10 654285882145 0 1 2 3 7 6 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                                        · exact Or.inr (fast10 662909109025 0 1 2 3 7 4 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                                                  · exact Or.inr (fast10 225608899105 0 1 9 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 113500225020160 2 3 9 6 7 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_2 G b2_8))
                                          · exact Or.inr (fast10 298658970145 0 1 3 9 8 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                      · rcases e30 G with r3_6|b3_6
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 167126927173425 0 5 1 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_1 G r1_5) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                          · exact Or.inr (fast10 111327576666625 0 2 3 9 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 132604486754560 2 3 6 4 5 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                                  · exact Or.inr (fast10 564374313505 0 1 8 4 5 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 150858484752640 2 3 9 8 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6))
                      · exact Or.inr (fast10 74321630798080 2 3 10 11 7 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e29 G with r3_5|b3_5
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 9896735373345 0 1 6 7 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_0 G r0_10))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 8349420836385 0 1 4 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 9931695605025 0 1 5 3 2 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 167143004393505 0 1 6 8 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 76416871209505 0 1 7 11 10 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 580731116065 0 1 7 5 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 507687311905 0 1 7 6 4 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 516306606625 0 1 7 5 4 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · rcases e22 G with r2_6|b2_6
                · rcases e15 G with r1_7|b1_7
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 150634250794545 0 4 1 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_1 G r1_4) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 132217977844225 0 2 3 9 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 76416870226465 0 1 7 11 10 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 148659998368000 2 3 9 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
          · rcases e32 G with r3_8|b3_8
            · rcases e58 G with r9_10|b9_10
              · rcases e57 G with r8_11|b8_11
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 10475428668705 0 1 5 4 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 10476549334305 0 1 6 7 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 165287524599585 0 1 5 8 9 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 581236398625 0 1 4 6 7 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 106134283459105 0 1 4 5 7 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 113800800082465 0 1 4 5 7 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 516843346465 0 1 4 5 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · rcases e17 G with r1_9|b1_9
      · rcases e6 G with r0_8|b0_8
        · rcases e37 G with r4_7|b4_7
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 10412446973985 0 1 5 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 10412160647265 0 5 4 7 6 1 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) r8_10 (r10_0 G r0_10))
              · exact Or.inr (fast10 70885594182145 0 2 3 11 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 10112047544385 0 8 9 1 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_1 G r1_9) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
            · rcases e16 G with r1_8|b1_8
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 167134361904945 0 8 1 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_1 G r1_8) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e15 G with r1_7|b1_7
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 167135515010865 0 8 1 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_1 G r1_8) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 167134362887985 0 8 1 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_1 G r1_8) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e42 G with r5_6|b5_6
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 10412699615265 0 1 4 5 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 8349471278625 0 1 6 5 4 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 167341965967425 0 8 9 1 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 167155920471585 0 1 4 5 6 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 148659998368000 2 3 9 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                                    · exact Or.inr (fast10 93022133428480 2 3 5 10 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 167341958629185 0 8 9 1 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 6150397589025 0 1 4 5 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 8349423055905 0 1 3 2 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e50 G with r6_10|b6_10
                                        · rcases e23 G with r2_7|b2_7
                                          · exact Or.inl (fast9 8350859277345 0 1 3 2 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                          · rcases e58 G with r9_10|b9_10
                                            · rcases e2 G with r0_4|b0_4
                                              · exact Or.inl (fast9 8349419722305 0 4 5 1 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                              · rcases e52 G with r7_8|b7_8
                                                · exact Or.inl (fast9 6152372892705 0 1 3 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                                · rcases e40 G with r4_10|b4_10
                                                  · rcases e53 G with r7_9|b7_9
                                                    · exact Or.inl (fast9 6087948383265 0 1 3 2 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                                    · rcases e3 G with r0_5|b0_5
                                                      · exact Or.inl (fast9 8349418739265 0 5 4 1 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                      · rcases e10 G with r1_2|b1_2
                                                        · rcases e57 G with r8_11|b8_11
                                                          · rcases e1 G with r0_3|b0_3
                                                            · exact Or.inl (fast9 130395212619825 0 3 1 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_1 G r1_3) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                                            · rcases e34 G with r3_10|b3_10
                                                              · rcases e21 G with r2_5|b2_5
                                                                · exact Or.inl (fast9 165442144764705 0 1 2 5 4 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                                                                · rcases e54 G with r7_10|b7_10
                                                                  · rcases e49 G with r6_9|b6_9
                                                                    · exact Or.inl (fast9 164342729294625 0 1 2 3 10 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                                    · exact Or.inr (fast10 70885594182145 0 2 3 11 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                                                  · exact Or.inr (fast10 76447744602625 0 2 3 11 10 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                                              · exact Or.inr (fast10 92940419019265 0 2 3 10 11 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                                          · exact Or.inr (fast10 106134357225985 0 2 3 6 7 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                                        · exact Or.inr (fast10 509115450145 0 1 2 3 4 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 113474555879680 2 3 9 8 7 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_2 G b2_6))
                                            · exact Or.inr (fast10 148870448554240 2 3 5 4 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                                        · exact Or.inr (fast10 150922909262080 2 3 8 9 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6))
                                    · exact Or.inr (fast10 363083479585 0 1 3 8 9 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                · exact Or.inr (fast10 148659998368000 2 3 9 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 167341965967425 0 8 9 1 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 71096044368385 0 2 3 11 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 113938310705665 0 2 3 6 7 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_0 G b0_9))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 167341932413025 0 8 9 6 7 1 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7) r1_5 r5_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 111052692101665 0 1 4 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 141100245555745 0 1 4 8 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e42 G with r5_6|b5_6
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 165506619605025 0 1 6 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 76446928640545 0 1 7 11 10 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 580698675745 0 1 7 6 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 141245104364065 0 1 7 5 4 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 141027136870945 0 1 8 9 4 5 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · rcases e42 G with r5_6|b5_6
          · rcases e54 G with r7_10|b7_10
            · rcases e34 G with r3_10|b3_10
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 167125822305825 0 1 6 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e10 G with r1_2|b1_2
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 9897876210465 0 1 2 3 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 5499295187745 0 1 2 3 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 162729171616545 0 1 2 10 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_0 G r0_11))
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 167415515185185 0 1 8 9 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 141027136870945 0 1 8 9 4 5 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 71031620841985 0 2 3 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 88623973679905 0 1 2 3 11 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 93022020186625 0 2 3 10 11 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 76529345769985 0 2 3 11 10 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 71031619858945 0 2 3 11 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 140962712361505 0 1 9 8 4 5 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 74218383841825 0 1 10 11 7 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_698 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (r0_11 : G.red 0 11) (b4_8 : G.blue 4 8) (b5_7 : G.blue 5 7) (r0_10 : G.red 0 10) (_r1_11 : G.red 1 11) (r1_6 : G.red 1 6) (b2_10 : G.blue 2 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e42 G with r5_6|b5_6
  · rcases e17 G with r1_9|b1_9
    · rcases e48 G with r6_8|b6_8
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 167568203907105 0 1 6 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e47 G with r5_11|b5_11
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 167157278441505 0 1 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 111276570181665 0 1 9 8 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e11 G with r1_3|b1_3
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 158699167429665 0 1 3 2 9 8 6 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) r5_11 (r11_0 G r0_11))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e12 G with r1_4|b1_4
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 150634543199265 0 1 3 2 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 10412699615265 0 1 4 5 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 9930088461345 0 1 3 2 4 5 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 r6_8 r8_10 (r10_0 G r0_10))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 148461006630945 0 1 3 7 6 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 151002579927105 0 5 4 1 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169550148870400 2 3 9 8 4 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10))
                            · exact Or.inr (fast10 167489231349505 0 5 4 8 9 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                      · exact Or.inr (fast10 167489229252385 0 1 4 8 9 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                    · exact Or.inr (fast10 3743610852385 0 1 10 2 3 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_0 G b0_7))
                · rcases e7 G with r0_9|b0_9
                  · rcases e59 G with r9_11|b9_11
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 165506619605025 0 1 6 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 158909498414625 0 1 5 4 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 151139902309665 0 1 5 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 150635077253665 0 1 3 5 4 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                        · exact Or.inr (fast10 167562243945505 0 1 3 2 8 9 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                    · exact Or.inr (fast10 111534405071905 0 1 3 2 10 11 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_0 G b0_7))
                  · exact Or.inr (fast10 111778403464225 0 1 3 2 10 11 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 169550117413120 2 3 9 8 4 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_2 G b2_10))
      · exact Or.inr (fast10 169550368088320 2 3 9 8 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_2 G b2_10))
    · exact Or.inr (fast10 150858316974625 0 1 9 8 4 5 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
  · exact Or.inr (fast10 169550400528640 2 3 9 8 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))

theorem b910_699 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (b0_11 : G.blue 0 11) (r5_8 : G.red 5 8) (r2_4 : G.red 2 4) (r1_10 : G.red 1 10) (r5_9 : G.red 5 9) (r4_8 : G.red 4 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · exact Or.inl (fast9 150856433759760 1 5 9 8 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
  · rcases e1 G with r0_3|b0_3
    · exact Or.inl (fast9 3659318925345 0 1 10 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
    · rcases e52 G with r7_8|b7_8
      · rcases e30 G with r3_6|b3_6
        · exact Or.inl (fast9 9931946415120 1 5 4 2 3 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_1 G r1_10))
        · rcases e58 G with r9_10|b9_10
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 3605781676065 0 1 10 9 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 10477038162960 1 5 4 2 3 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_8 (r8_9 G) r9_10 (r10_1 G r1_10))
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 10477122028560 1 5 4 2 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_1 G r1_10))
                · rcases e6 G with r0_8|b0_8
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 8284995347745 0 1 5 4 2 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 111366475087905 0 1 5 9 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 113838111589665 0 1 5 4 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 76319541952545 0 1 5 11 10 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 9315790697505 0 1 3 2 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e16 G with r1_8|b1_8
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 5949409984545 0 1 7 6 10 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 131980861965345 0 1 7 2 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 3612073166625 0 1 10 9 5 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_0 G r0_8))
                                          · rcases e2 G with r0_4|b0_4
                                            · exact Or.inl (fast9 76308687685665 0 1 5 11 10 9 8 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_4 (r4_0 G r0_4))
                                            · rcases e46 G with r5_10|b5_10
                                              · rcases e42 G with r5_6|b5_6
                                                · exact Or.inl (fast9 113838985838625 0 1 7 6 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                · exact Or.inr (fast10 113251184161825 0 1 3 2 7 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 131943099937825 0 1 3 2 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 92949115320865 0 1 3 10 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 130032433388065 0 1 8 9 3 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e48 G with r6_8|b6_8
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 111358170497040 1 4 5 9 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                                    · exact Or.inr (fast10 94560302889505 0 1 4 5 11 10 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 3614086397985 0 1 10 9 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 105852060578305 0 2 3 9 8 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                · rcases e17 G with r1_9|b1_9
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e19 G with r1_11|b1_11
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 9315790697505 0 1 3 2 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 57763022898465 0 1 11 10 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 150634258381345 0 1 3 7 6 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 53356483942945 0 1 11 5 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 88549512934945 0 1 4 5 11 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 140960918317345 0 1 9 8 6 4 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 176209750677025 0 1 8 9 3 2 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e47 G with r5_11|b5_11
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 9315790697505 0 1 3 2 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 76454716442145 0 1 5 11 10 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_2 G r2_10) r2_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 3339461133345 0 1 10 2 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 186299379515425 0 1 7 6 5 4 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_3 G b3_9) b3_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 73705939560225 0 1 10 11 5 3 2 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_4 r4_8 (r8_0 G r0_8))
                                · exact Or.inr (fast10 150635077253665 0 1 3 5 4 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                          · exact Or.inr (fast10 131942274406945 0 1 7 6 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 185818379928865 0 1 7 3 2 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e3 G with r0_5|b0_5
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 73699048292385 0 1 10 11 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 6619678639905 0 1 6 7 8 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10) r2_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 3594897491745 0 1 10 9 8 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                              · rcases e59 G with r9_11|b9_11
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 9302908941345 0 1 3 2 4 8 9 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 59669990606625 0 1 11 9 8 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10) r2_4 (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 53439148490785 0 1 11 7 6 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 141400897565185 0 2 3 5 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e39 G with r4_9|b4_9
                              · rcases e15 G with r1_7|b1_7
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 6971614298145 0 1 7 6 9 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 361592424225 0 1 7 8 9 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                    · exact Or.inr (fast10 186032287217665 0 8 9 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 130404669490465 0 1 7 6 2 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 93022130283265 0 3 2 10 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 57838009353505 0 1 11 10 2 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e25 G with r2_9|b2_9
                          · rcases e57 G with r8_11|b8_11
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 73699047317760 2 3 10 11 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 6957850785825 0 1 5 8 9 10 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_0 G r0_4))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 10330522552080 1 5 6 7 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_1 G r1_10))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 111630504575760 1 4 2 3 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                                    · exact Or.inr (fast10 123808426197025 0 1 4 5 6 7 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_3 G b3_11) b3_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 105851493364225 0 2 3 9 8 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 106215952840705 0 5 4 6 7 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 113912534237185 0 5 4 6 7 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 186032322987265 0 8 9 3 2 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e3 G with r0_5|b0_5
            · rcases e15 G with r1_7|b1_7
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 580702831905 0 1 7 6 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 94588947136545 0 1 7 6 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 580635739425 0 1 7 3 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 111068669544225 0 1 7 8 10 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_5 G) (r5_0 G r0_5))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 22357239585 0 1 7 6 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 150646522529040 1 7 8 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_8 (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 22608897825 0 1 6 7 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 113799509350945 0 1 6 4 5 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 88540855900705 0 1 4 5 11 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_6 G b6_11) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e14 G with r1_6|b1_6
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 7176900006945 0 1 4 2 3 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 434923702305 0 1 6 7 8 9 5 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) r2_4 (r4_0 G r0_4))
                                      · exact Or.inr (fast10 111340461564160 2 3 8 9 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                                    · exact Or.inr (fast10 130105448477185 0 2 3 8 9 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 57546270341665 0 1 11 10 9 8 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                              · exact Or.inr (fast10 167633697659425 0 1 6 7 3 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                            · exact Or.inr (fast10 186397353010465 0 1 4 6 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 111340735724065 0 1 8 9 10 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
              · rcases e29 G with r3_5|b3_5
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 3659322001185 0 1 10 8 9 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                  · exact Or.inr (fast10 148847259392545 0 1 7 6 4 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 186368099971105 0 1 7 6 4 5 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 b9_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 111327576666625 0 2 3 9 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · rcases e47 G with r5_11|b5_11
        · rcases e17 G with r1_9|b1_9
          · rcases e3 G with r0_5|b0_5
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 5720906426145 0 1 9 8 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
              · rcases e12 G with r1_4|b1_4
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 95137830208545 0 1 4 2 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 35493729825 0 1 6 7 3 2 4 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 r4_8 (r8_5 G r5_8) (r5_0 G r0_5))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 579880764705 0 1 6 3 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 580954490145 0 1 6 7 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 370501158945 0 1 6 7 9 8 4 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) r2_5 (r5_0 G r0_5))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 148459849208865 0 1 4 2 3 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 148459849331745 0 1 3 2 4 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                    · rcases e46 G with r5_10|b5_10
                                      · rcases e50 G with r6_10|b6_10
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 113252253238305 0 1 4 2 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                          · rcases e37 G with r4_7|b4_7
                                            · exact Or.inl (fast9 7178057613345 0 1 4 7 6 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                            · rcases e29 G with r3_5|b3_5
                                              · exact Or.inl (fast9 5720906303265 0 1 9 8 10 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                              · rcases e59 G with r9_11|b9_11
                                                · exact Or.inl (fast9 92801418657825 0 1 6 10 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                                · exact Or.inr (fast10 176576679718945 0 1 3 5 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                        · exact Or.inr (fast10 167488272742945 0 1 3 8 9 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 185818916795425 0 1 3 2 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186115546427905 0 2 3 9 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186325682848000 2 5 4 6 7 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_2 G b2_11))
                    · exact Or.inr (fast10 167560683223585 0 1 6 7 8 9 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                · exact Or.inr (fast10 186325680750625 0 1 4 6 7 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 57827442251280 1 5 11 10 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_1 G r1_9))
              · exact Or.inr (fast10 186325682847745 0 5 4 6 7 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e50 G with r6_10|b6_10
            · rcases e29 G with r3_5|b3_5
              · rcases e3 G with r0_5|b0_5
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 3299954157345 0 1 10 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 7995487822080 2 3 5 9 8 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 7699135087905 0 1 5 3 2 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 3742335762465 0 1 10 6 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 8349419980065 0 1 5 3 2 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 5498440419105 0 1 7 6 10 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                  · rcases e21 G with r2_5|b2_5
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 148459849331745 0 1 3 2 4 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 148730526900480 2 3 5 9 8 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                                        · rcases e26 G with r2_10|b2_10
                                          · rcases e43 G with r5_7|b5_7
                                            · rcases e58 G with r9_10|b9_10
                                              · exact Or.inl (fast9 3594897491745 0 1 10 9 8 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                              · exact Or.inr (fast10 186398728533025 0 1 3 2 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 727332631585 0 1 3 2 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 111778537157665 0 1 3 2 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 176130575779105 0 1 9 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 186025075228705 0 1 9 3 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 140962269993505 0 1 9 8 7 6 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 167350549061665 0 1 9 8 7 6 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                · rcases e25 G with r2_9|b2_9
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 10185382847760 1 5 8 9 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_1 G r1_10))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 151002462762000 1 5 3 2 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_1 G r1_10))
                      · exact Or.inr (fast10 140962269993505 0 1 9 8 7 6 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 105761299059745 0 1 9 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 224790026785 0 1 9 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 148658850929185 0 1 9 8 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 176219951215105 0 2 3 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))

theorem b910_700 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (b0_11 : G.blue 0 11) (r5_8 : G.red 5 8) (r2_4 : G.red 2 4) (r1_10 : G.red 1 10) (r5_9 : G.red 5 9) (b4_8 : G.blue 4 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e10 G with r1_2|b1_2
    · rcases e30 G with r3_6|b3_6
      · exact Or.inl (fast9 7178309087760 1 2 3 6 7 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
      · rcases e42 G with r5_6|b5_6
        · rcases e19 G with r1_11|b1_11
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 167156996125200 1 2 3 7 6 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_8 r8_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e58 G with r9_10|b9_10
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 3299699300385 0 1 10 7 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 167144932258320 1 2 3 8 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 8351115313680 1 2 4 5 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 6004523680545 0 1 2 3 10 8 9 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_6 (r6_0 G r0_6))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 5499295187745 0 1 2 3 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 5525885436705 0 1 2 3 10 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) r5_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 6117769888545 0 1 2 3 10 7 6 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_0 G r0_9))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 5537949303585 0 1 2 3 10 7 6 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_0 G r0_8))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 62674434327585 0 1 11 2 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 169623408751105 0 2 3 9 8 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 132149258371105 0 1 9 3 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 176147178817825 0 1 9 8 4 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 186042783465505 0 1 9 8 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186398443713025 0 2 3 7 6 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 53357536778785 0 1 11 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 176220771070465 0 2 3 9 8 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
    · exact Or.inr (fast10 176293778244385 0 1 2 3 9 8 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
  · exact Or.inr (fast10 186116083167745 0 2 3 9 8 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_701 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (b0_11 : G.blue 0 11) (r5_8 : G.red 5 8) (r2_4 : G.red 2 4) (r1_10 : G.red 1 10) (b5_9 : G.blue 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · rcases e54 G with r7_10|b7_10
    · rcases e8 G with r0_10|b0_10
      · rcases e10 G with r1_2|b1_2
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 10331661288225 0 1 2 3 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_0 G r0_10))
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 9923644883745 0 1 2 4 5 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
            · rcases e19 G with r1_11|b1_11
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 10404563780385 0 1 2 4 5 8 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_0 G r0_10))
                · rcases e46 G with r5_10|b5_10
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 3951374464545 0 1 10 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 9897873007905 0 1 5 4 2 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 151139904652065 0 1 2 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 9915052611105 0 1 5 8 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                              · rcases e34 G with r3_10|b3_10
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 9919350719265 0 1 2 3 8 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 9927820338465 0 1 5 4 2 3 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_7 G r7_8) r7_10 (r10_0 G r0_10))
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 150654574609185 0 1 2 3 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 176430084862465 0 2 3 6 7 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 93047909528065 0 2 3 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 62706527073825 0 1 11 5 4 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 123695937198625 0 1 7 6 4 5 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 186231199117825 0 2 3 6 7 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186093794701825 0 2 3 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 53327479347745 0 1 11 7 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 176268014732065 0 1 2 3 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 169601939157505 0 2 3 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 186094613574145 0 2 3 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 176285194596865 0 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))

theorem b910_702 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (b0_11 : G.blue 0 11) (r5_8 : G.red 5 8) (r2_4 : G.red 2 4) (b1_10 : G.blue 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e48 G with r6_8|b6_8
  · rcases e39 G with r4_9|b4_9
    · rcases e29 G with r3_5|b3_5
      · rcases e52 G with r7_8|b7_8
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 515550627105 0 1 5 3 2 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 517815551265 0 1 5 3 2 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
            · rcases e47 G with r5_11|b5_11
              · rcases e16 G with r1_8|b1_8
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 92371868424225 0 1 8 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 10411004282145 0 1 5 3 2 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 76447737258240 2 3 5 11 10 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e38 G with r4_8|b4_8
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 75902645510400 2 3 5 11 10 6 7 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_4 G r4_8) (r4_2 G r2_4))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 129764728316160 2 3 7 6 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 129764979974400 2 3 6 7 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 70950263005440 2 3 5 11 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                                      · rcases e43 G with r5_7|b5_7
                                        · rcases e2 G with r0_4|b0_4
                                          · exact Or.inl (fast9 36093641505 0 1 2 3 5 7 6 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_0 G r0_4))
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 654568342305 0 1 2 3 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                            · rcases e14 G with r1_6|b1_6
                                              · exact Or.inl (fast9 444684644880 1 2 3 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                                              · rcases e57 G with r8_11|b8_11
                                                · rcases e34 G with r3_10|b3_10
                                                  · exact Or.inl (fast9 92947394015760 1 2 3 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_1 G r1_8))
                                                  · rcases e24 G with r2_8|b2_8
                                                    · rcases e6 G with r0_8|b0_8
                                                      · rcases e35 G with r3_11|b3_11
                                                        · exact Or.inl (fast9 88549347509025 0 1 2 3 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                                        · rcases e46 G with r5_10|b5_10
                                                          · rcases e22 G with r2_6|b2_6
                                                            · exact Or.inl (fast9 589826556705 0 1 2 6 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                                            · rcases e3 G with r0_5|b0_5
                                                              · exact Or.inl (fast9 371641811745 0 1 2 4 9 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                                              · exact Or.inr (fast10 73668766557985 0 1 10 11 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                                          · exact Or.inr (fast10 129744575437345 0 1 6 4 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                                      · rcases e23 G with r2_7|b2_7
                                                        · rcases e46 G with r5_10|b5_10
                                                          · rcases e35 G with r3_11|b3_11
                                                            · exact Or.inl (fast9 76454719599120 1 2 3 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_1 G r1_8))
                                                            · rcases e27 G with r2_11|b2_11
                                                              · exact Or.inl (fast9 167350807691520 2 4 9 8 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_2 G r2_11))
                                                              · exact Or.inr (fast10 111713223477025 0 1 6 7 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                                          · exact Or.inr (fast10 129744575437345 0 1 6 4 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                                        · exact Or.inr (fast10 93022062675745 0 1 6 10 11 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 95284973565985 0 1 6 7 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 111631619103265 0 1 6 7 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 73669518203425 0 1 10 11 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                    · rcases e3 G with r0_5|b0_5
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e43 G with r5_7|b5_7
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 148446964376865 0 1 8 4 2 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                            · rcases e11 G with r1_3|b1_3
                                              · exact Or.inl (fast9 28044506145 0 1 3 2 4 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                              · rcases e35 G with r3_11|b3_11
                                                · exact Or.inl (fast9 141025260959265 0 1 8 9 4 2 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                                · rcases e46 G with r5_10|b5_10
                                                  · rcases e51 G with r6_11|b6_11
                                                    · exact Or.inl (fast9 106134098223360 2 3 5 7 6 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                                                    · rcases e24 G with r2_8|b2_8
                                                      · rcases e14 G with r1_6|b1_6
                                                        · exact Or.inl (fast9 22608774945 0 1 6 7 8 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                        · rcases e6 G with r0_8|b0_8
                                                          · rcases e19 G with r1_11|b1_11
                                                            · exact Or.inl (fast9 53364973327905 0 1 11 5 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                                                            · rcases e15 G with r1_7|b1_7
                                                              · exact Or.inl (fast9 589220501025 0 1 7 5 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                                                              · rcases e32 G with r3_8|b3_8
                                                                · rcases e40 G with r4_10|b4_10
                                                                  · exact Or.inl (fast9 148472728012065 0 1 5 3 2 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                                  · rcases e42 G with r5_6|b5_6
                                                                    · rcases e53 G with r7_9|b7_9
                                                                      · rcases e22 G with r2_6|b2_6
                                                                        · exact Or.inl (fast9 590393394465 0 1 5 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                                                        · rcases e59 G with r9_11|b9_11
                                                                          · exact Or.inl (fast9 132393779331105 0 1 5 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                          · exact Or.inr (fast10 113596130935585 0 1 2 3 9 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                                                                      · exact Or.inr (fast10 186162791072545 0 1 2 3 9 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                                                                    · exact Or.inr (fast10 167128542429985 0 1 2 3 6 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                                                · rcases e49 G with r6_9|b6_9
                                                                  · rcases e25 G with r2_9|b2_9
                                                                    · exact Or.inl (fast9 453239653665 0 1 5 3 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                                                    · exact Or.inr (fast10 186116082787105 0 1 2 9 8 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                                  · exact Or.inr (fast10 186253521732385 0 1 2 3 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                          · exact Or.inr (fast10 76528566175585 0 6 7 11 10 1 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                                      · exact Or.inr (fast10 186180507296545 0 1 2 8 9 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                  · exact Or.inr (fast10 167128543413025 0 1 2 3 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 185819704214305 0 1 2 3 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 134512084271905 0 1 2 3 9 8 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                                      · exact Or.inr (fast10 113251185148705 0 1 2 3 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 73668798015265 0 1 10 11 7 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 3879513528865 0 1 10 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 3849456097825 0 1 10 7 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 148733006197345 0 2 3 9 8 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · rcases e31 G with r3_7|b3_7
                · rcases e58 G with r9_10|b9_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 113821801324800 2 3 7 6 8 11 10 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_2 G r2_4))
                    · exact Or.inr (fast10 105852312236545 0 2 3 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 111328395538945 0 2 3 9 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 73669549660705 0 1 10 11 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · rcases e47 G with r5_11|b5_11
          · rcases e40 G with r4_10|b4_10
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 131963749474560 2 3 7 6 8 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4))
              · rcases e3 G with r0_5|b0_5
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 360837449505 0 1 6 8 9 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                  · exact Or.inr (fast10 186115545903745 0 2 3 9 8 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e10 G with r1_2|b1_2
                  · rcases e27 G with r2_11|b2_11
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 8349422076705 0 1 2 3 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 515552723745 0 1 2 3 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 444936303120 1 2 3 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 76381852934400 2 3 5 11 10 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                            · exact Or.inr (fast10 361727878945 0 1 7 8 9 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 73669303428385 0 1 10 11 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 371391546145 0 1 2 3 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 3880050268705 0 1 10 4 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 176219951215105 0 2 3 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 73668730788385 0 1 10 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 74218478213665 0 1 10 11 7 6 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 74248542525985 0 1 10 11 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_703 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (b0_11 : G.blue 0 11) (r5_8 : G.red 5 8) (b2_4 : G.blue 2 4) (r1_8 : G.red 1 8) (r7_10 : G.red 7 10) (r5_6 : G.red 5 6) (r1_9 : G.red 1 9) (r6_8 : G.red 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e41 G with r4_11|b4_11
  · exact Or.inl (fast9 76520867692560 1 5 4 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
  · rcases e1 G with r0_3|b0_3
    · rcases e27 G with r2_11|b2_11
      · exact Or.inl (fast9 129743784548385 0 1 5 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
      · rcases e35 G with r3_11|b3_11
        · exact Or.inl (fast9 148452947300385 0 1 5 8 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 7715458947105 0 1 5 8 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
          · rcases e46 G with r5_10|b5_10
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 4421504243745 0 1 5 10 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 7921622618145 0 1 9 8 6 7 10 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_0 G r0_3))
                · rcases e57 G with r8_11|b8_11
                  · rcases e15 G with r1_7|b1_7
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 5516469245985 0 1 5 8 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 6628547008545 0 1 5 6 7 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 169541809619200 2 8 9 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
                    · exact Or.inr (fast10 185818344159265 0 1 7 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 169840779485440 2 7 6 4 5 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10))
            · rcases e53 G with r7_9|b7_9
              · rcases e38 G with r4_8|b4_8
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 23457994785 0 1 5 4 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 150801474781200 1 9 7 6 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_1 G r1_10))
                      · exact Or.inr (fast10 179222379599905 0 1 10 5 4 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 99181122822400 2 3 9 8 11 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10))
                · rcases e19 G with r1_11|b1_11
                  · rcases e5 G with r0_7|b0_7
                    · rcases e49 G with r6_9|b6_9
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 499913889825 0 1 5 8 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 76375658602545 0 3 1 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_1 G r1_3) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 186186841142305 0 1 3 2 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 64215223640320 2 3 11 7 6 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_2 G b2_10))
                    · exact Or.inr (fast10 167424812265985 0 2 3 9 8 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                  · exact Or.inr (fast10 53357536778785 0 1 11 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 186093794701825 0 2 3 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e58 G with r9_10|b9_10
      · rcases e2 G with r0_4|b0_4
        · exact Or.inl (fast9 5787057979425 0 1 8 9 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
        · rcases e57 G with r8_11|b8_11
          · rcases e28 G with r3_4|b3_4
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 113902535001360 1 5 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 654565393680 1 5 4 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e18 G with r1_10|b1_10
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 8836732957200 1 2 3 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_1 G r1_8))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 151075476948240 1 5 4 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_1 G r1_10))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 8836729750800 1 5 4 3 2 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_1 G r1_8))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 148680581578785 0 1 9 5 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 6152123531280 1 5 4 3 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                              · exact Or.inr (fast10 113912531944225 0 1 2 6 7 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 176268014732065 0 1 2 3 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 148886453747745 0 1 5 6 7 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 590392542480 1 5 4 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8))
                        · exact Or.inr (fast10 74328805050145 0 1 10 11 4 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 74150614557985 0 1 10 11 2 3 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
            · rcases e6 G with r0_8|b0_8
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 6981338529825 0 1 5 4 9 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                · rcases e14 G with r1_6|b1_6
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 8286657380385 0 1 6 5 4 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 94598667977505 0 1 2 3 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 8836732699425 0 1 2 3 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 8286686429985 0 1 2 3 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 10476589167120 1 2 3 7 6 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) r9_10 (r10_1 G r1_10))
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 8286690803745 0 1 4 5 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 148680581578785 0 1 9 5 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 6959869735440 1 2 3 8 9 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_1 G r1_5))
                                      · exact Or.inr (fast10 176293782188065 0 1 4 5 9 8 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 73668730911265 0 1 10 11 7 6 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 148680581578785 0 1 9 5 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                        · exact Or.inr (fast10 176268014732065 0 1 2 3 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 6637136938785 0 1 5 6 7 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_0 G r0_8))
                      · exact Or.inr (fast10 88477450803745 0 1 6 7 11 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 95177600042785 0 1 6 7 11 10 2 3 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_0 G b0_4))
              · rcases e26 G with r2_10|b2_10
                · rcases e21 G with r2_5|b2_5
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 5942493053985 0 1 5 2 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 130396551398160 1 5 2 3 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 8351115125520 1 3 2 5 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                          · rcases e59 G with r9_11|b9_11
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 149079474765840 1 5 4 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 94598670074640 1 5 2 3 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_1 G r1_8))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 113548351176720 1 5 4 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 6152123335440 1 5 2 3 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                                    · exact Or.inr (fast10 93022130286625 0 1 3 10 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 141400893371425 0 1 3 2 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 88623479686945 0 1 6 7 11 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 176139165713665 0 8 9 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 95220549191425 0 4 6 7 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e10 G with r1_2|b1_2
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 75906693476880 1 2 3 11 10 7 6 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_1 G r1_8))
              · rcases e3 G with r0_5|b0_5
                · rcases e15 G with r1_7|b1_7
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 8836732957200 1 2 3 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_1 G r1_8))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 75902399546145 0 1 2 11 10 7 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_0 G r0_5))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 5533655384865 0 1 2 3 10 7 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_0 G r0_5))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 8131255468065 0 1 7 6 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 148868743299105 0 1 7 6 8 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                              · rcases e14 G with r1_6|b1_6
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 76383368773665 0 1 6 11 10 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 9305403359265 0 1 4 5 6 8 9 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 105852312236545 0 2 3 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 106134346373665 0 1 4 6 7 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 106132992727585 0 1 6 4 5 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 8351115129360 1 2 3 5 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                            · exact Or.inr (fast10 176512255209985 0 2 3 5 4 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 53139064006945 0 1 11 8 9 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 176511143736865 0 1 7 6 4 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 105851493364225 0 2 3 9 8 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 123516968649505 0 1 2 3 9 8 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
      · rcases e3 G with r0_5|b0_5
        · rcases e12 G with r1_4|b1_4
          · rcases e15 G with r1_7|b1_7
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 92802307325985 0 1 7 10 11 9 8 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_0 G r0_5))
              · rcases e21 G with r2_5|b2_5
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 111274022172705 0 1 9 8 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 129764728768545 0 1 7 6 8 10 11 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_0 G r0_5))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 6619426486305 0 1 7 6 8 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_0 G r0_5))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 8836730606625 0 1 5 2 3 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 94598670254145 0 5 4 1 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 94598672351265 0 1 4 5 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 32619324705 0 1 4 5 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 32621413665 0 1 4 3 2 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 654567474465 0 1 4 5 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 53503565661985 0 1 11 7 6 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 57546521999905 0 1 11 10 9 8 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                              · exact Or.inr (fast10 57521037928225 0 1 11 10 9 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 132604515066625 0 3 2 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                · rcases e32 G with r3_8|b3_8
                  · rcases e6 G with r0_8|b0_8
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 92394151245345 0 1 7 10 11 2 3 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_0 G r0_5))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 129782439247905 0 1 5 6 7 10 11 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_0 G r0_8))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 94598670254145 0 5 4 1 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e5 G with r0_7|b0_7
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 131965391142945 0 1 4 5 8 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 94598672351265 0 1 4 5 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 435814613025 0 1 4 3 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                    · rcases e52 G with r7_8|b7_8
                                      · rcases e24 G with r2_8|b2_8
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 36863964705 0 1 4 5 6 2 3 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                          · rcases e18 G with r1_10|b1_10
                                            · rcases e26 G with r2_10|b2_10
                                              · exact Or.inl (fast9 7736934991905 0 1 4 5 6 7 10 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_2 G r2_10) r2_8 (r8_0 G r0_8))
                                              · rcases e34 G with r3_10|b3_10
                                                · exact Or.inl (fast9 7736935022625 0 1 4 5 6 7 10 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_3 G r3_10) r3_8 (r8_0 G r0_8))
                                                · rcases e38 G with r4_8|b4_8
                                                  · rcases e57 G with r8_11|b8_11
                                                    · exact Or.inl (fast9 148474423345185 0 1 4 5 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                    · exact Or.inr (fast10 109150028243200 2 3 10 9 8 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                                                  · exact Or.inr (fast10 62079461861665 0 1 11 5 4 8 9 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 73668730922785 0 1 10 11 7 6 2 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 57543980853025 0 1 11 10 9 8 2 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 53358073518625 0 1 11 4 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 53054279276065 0 1 11 9 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 53052887771425 0 1 11 9 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 132604518203905 0 2 5 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 111340461564160 2 3 8 9 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
            · exact Or.inr (fast10 186368093681185 0 1 7 6 4 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 113800862997025 0 1 4 6 7 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 111327576666625 0 2 3 9 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_704 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (_r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (b0_11 : G.blue 0 11) (r5_8 : G.red 5 8) (b2_4 : G.blue 2 4) (r1_8 : G.red 1 8) (r7_10 : G.red 7 10) (r5_6 : G.red 5 6) (r1_9 : G.red 1 9) (b6_8 : G.blue 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · rcases e3 G with r0_5|b0_5
    · rcases e41 G with r4_11|b4_11
      · exact Or.inl (fast9 57828889985040 1 4 11 10 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_1 G r1_9))
      · rcases e15 G with r1_7|b1_7
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 94847785500705 0 1 8 9 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
          · rcases e29 G with r3_5|b3_5
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 111274022176545 0 1 9 8 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 8350007842320 1 7 6 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                · rcases e11 G with r1_3|b1_3
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 7732645082145 0 1 3 2 6 7 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_0 G r0_5))
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 57828889862160 1 3 11 10 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 371924677665 0 1 3 2 9 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) r5_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 129766401257505 0 1 3 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 5722633469985 0 1 9 8 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                              · rcases e19 G with r1_11|b1_11
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 57610953818145 0 1 11 10 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 70950017708545 0 2 3 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 53284522592545 0 1 11 7 6 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_0 G b0_4))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e45 G with r5_9|b5_9
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 7178241979425 0 1 3 2 7 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 167415515316240 1 4 8 9 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                                · exact Or.inr (fast10 186251844286465 0 7 6 4 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 70886982234625 0 2 3 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 53294789846305 0 1 11 4 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 150931425475105 0 1 3 9 8 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
            · rcases e8 G with r0_10|b0_10
              · rcases e10 G with r1_2|b1_2
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 94560022709025 0 1 2 3 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 10194228805665 0 1 4 9 8 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 176366796747265 0 2 3 5 4 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 176574818566945 0 1 2 3 5 4 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 169904716460545 0 2 3 5 4 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 176356525176865 0 1 7 6 8 9 3 2 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_11 (b11_0 G b0_11))
    · exact Or.inr (fast10 176366794527745 0 5 4 2 3 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
  · exact Or.inr (fast10 176366792430625 0 1 4 2 3 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))

theorem b910_705 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (b0_11 : G.blue 0 11) (r5_8 : G.red 5 8) (b2_4 : G.blue 2 4) (r1_8 : G.red 1 8) (r7_10 : G.red 7 10) (b5_6 : G.blue 5 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e17 G with r1_9|b1_9
  · rcases e40 G with r4_10|b4_10
    · rcases e6 G with r0_8|b0_8
      · rcases e4 G with r0_6|b0_6
        · exact Or.inl (fast9 7922223808545 0 1 9 8 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
        · rcases e57 G with r8_11|b8_11
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 6087700119585 0 1 5 4 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e32 G with r3_8|b3_8
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 4438146385680 1 5 4 10 7 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_1 G r1_8))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 5537944338465 0 1 5 4 10 7 6 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) r3_8 (r8_0 G r0_8))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 146275432661025 0 1 5 4 10 7 6 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_8 G r8_11) (r8_0 G r0_8))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 5537826899745 0 1 5 4 10 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_0 G r0_8))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 111089332553505 0 1 5 4 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 8065958556705 0 1 3 2 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 148472730104865 0 1 3 2 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 7715465736225 0 1 3 8 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e12 G with r1_4|b1_4
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 130396551577665 0 5 4 1 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e18 G with r1_10|b1_10
                                          · rcases e46 G with r5_10|b5_10
                                            · rcases e26 G with r2_10|b2_10
                                              · exact Or.inl (fast9 7919929677345 0 1 9 8 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                              · rcases e37 G with r4_7|b4_7
                                                · exact Or.inl (fast9 94577068879905 0 1 3 8 11 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                                · exact Or.inr (fast10 185969205970945 0 9 8 6 7 4 5 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 186113927361025 0 2 3 9 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 74393270486305 0 1 10 11 2 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 176366792430625 0 1 4 2 3 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 6086848806945 0 1 7 6 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 113272054874145 0 1 7 6 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 4428926575905 0 1 7 10 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 186115797563425 0 1 3 9 8 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 176405453550625 0 1 3 2 4 5 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 176431217062945 0 1 3 2 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e48 G with r6_8|b6_8
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 6981338529825 0 1 5 4 9 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 4430663738640 1 5 4 10 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                                  · exact Or.inr (fast10 148711533663745 0 5 4 9 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 176366794527745 0 5 4 2 3 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 111327576666625 0 2 3 9 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e47 G with r5_11|b5_11
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 78078216149025 0 1 8 11 5 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 6841887459105 0 1 9 5 4 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_0 G r0_8))
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 94596659119905 0 1 4 5 11 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_0 G r0_8))
                              · exact Or.inr (fast10 176268012381985 0 1 4 5 9 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 176266340230945 0 1 7 6 9 3 2 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_0 G b0_11))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 76111123218465 0 1 9 11 10 4 5 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 176541213820705 0 1 7 6 5 4 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 185818344282145 0 1 7 6 3 5 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e10 G with r1_2|b1_2
                · rcases e45 G with r5_9|b5_9
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 148474418971425 0 1 2 3 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 146275432661025 0 1 5 4 10 7 6 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_8 G r8_11) (r8_0 G r0_8))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 6637142606625 0 1 2 6 7 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 7176900133665 0 1 2 3 4 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                              · rcases e7 G with r0_9|b0_9
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 95683291398945 0 1 2 3 11 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 93004035981345 0 1 7 10 11 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 176220771070465 0 2 3 9 8 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 176074742187265 0 9 8 3 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 176431219037185 0 5 4 2 3 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 6085976408865 0 1 2 3 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 185818343180065 0 1 7 6 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 176285194596865 0 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                · rcases e46 G with r5_10|b5_10
                  · rcases e39 G with r4_9|b4_9
                    · rcases e41 G with r4_11|b4_11
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 6087099482145 0 1 6 7 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 132313181847585 0 1 5 4 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 111640162271265 0 1 5 7 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 436603470625 0 1 2 3 8 9 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 176355778577185 0 1 2 3 8 9 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 176358202753825 0 1 2 3 8 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 186251382637345 0 1 2 3 8 9 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e14 G with r1_6|b1_6
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 4987902165105 0 5 4 10 7 6 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (fast10 105851493364225 0 2 3 9 8 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 176510325847585 0 1 6 5 4 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 176139166696705 0 8 9 3 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
    · rcases e48 G with r6_8|b6_8
      · rcases e11 G with r1_3|b1_3
        · rcases e53 G with r7_9|b7_9
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 75902399554320 1 3 2 11 10 7 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_1 G r1_5))
            · rcases e38 G with r4_8|b4_8
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 76520867692560 1 5 4 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e7 G with r0_9|b0_9
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 76520868544545 0 1 5 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 76520865411105 0 1 3 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 8351110935585 0 1 3 2 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 113891798679585 0 1 5 4 8 11 10 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_0 G r0_9))
                            · rcases e15 G with r1_7|b1_7
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 6152121234465 0 1 3 2 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 99181121839360 2 3 9 8 11 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_2 G b2_10))
                              · exact Or.inr (fast10 176511143736865 0 1 7 6 4 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 176219951215105 0 2 3 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 443800888080 1 3 2 6 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 57206122217505 0 1 11 10 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 93047901886465 0 5 4 10 11 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 53464917317665 0 1 11 7 6 5 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 176220771070465 0 2 3 9 8 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 186093793718785 0 2 3 9 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e52 G with r7_8|b7_8
          · rcases e8 G with r0_10|b0_10
            · rcases e53 G with r7_9|b7_9
              · rcases e38 G with r4_8|b4_8
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 150866179325985 0 1 9 7 6 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 151137218199585 0 1 5 4 8 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e14 G with r1_6|b1_6
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 150655699648545 0 1 6 7 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 9931846866465 0 1 5 4 3 2 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_8 r8_10 (r10_0 G r0_10))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 9931695605025 0 1 5 3 2 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 150651618227745 0 1 5 8 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 9919062607905 0 1 5 4 8 6 7 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) r2_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 181421976466465 0 1 3 2 10 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 185818915812385 0 1 3 2 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 130292182784545 0 1 6 5 4 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 94835722104865 0 1 3 9 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 176220771069985 0 1 3 9 8 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 186093793718305 0 1 3 9 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 169327062234145 0 1 3 2 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 186115546427425 0 1 3 9 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186113926377985 0 2 3 9 8 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 176130576762145 0 1 9 3 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
end WildCycles.Offset
