import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_540 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (r6_9 : G.red 6 9) (b0_5 : G.blue 0 5) (r1_7 : G.red 1 7) (b5_10 : G.blue 5 10) (b2_5 : G.blue 2 5) (r4_9 : G.red 4 9) (b3_10 : G.blue 3 10) (b7_8 : G.blue 7 8) (r1_6 : G.red 1 6) (r3_6 : G.red 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e26 G with r2_10|b2_10
  · rcases e32 G with r3_8|b3_8
    · exact Or.inl (fast9 167422153942800 1 6 4 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
    · rcases e12 G with r1_4|b1_4
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 95211959224080 1 4 6 7 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_1 G r1_9))
        · rcases e33 G with r3_9|b3_9
          · exact Or.inl (fast9 95177599518480 1 4 6 7 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_1 G r1_9))
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 130361435112720 1 7 6 3 2 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_1 G r1_9))
            · rcases e13 G with r1_5|b1_5
              · exact Or.inl (fast9 148436555093520 1 5 4 6 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
              · exact Or.inr (fast10 95146413947425 0 1 5 4 11 10 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 76485717161505 0 1 7 11 10 2 3 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_6 r6_9 (r9_0 G r0_9))
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 130361435112720 1 7 6 3 2 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_1 G r1_9))
          · exact Or.inr (fast10 76592160401185 0 1 4 11 10 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_0 G b0_9))
  · rcases e41 G with r4_11|b4_11
    · rcases e24 G with r2_8|b2_8
      · exact Or.inl (fast9 158837068285200 1 7 6 3 2 8 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_1 G r1_11))
      · rcases e6 G with r0_8|b0_8
        · rcases e27 G with r2_11|b2_11
          · exact Or.inl (fast9 106141577594145 0 1 6 3 2 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 111639957798945 0 1 7 6 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 106142936543265 0 1 3 6 7 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (fast10 94598930117665 0 1 3 2 11 10 6 7 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_0 G b0_5))
        · rcases e51 G with r6_11|b6_11
          · rcases e32 G with r3_8|b3_8
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 71022418425360 1 6 7 11 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
              · rcases e4 G with r0_6|b0_6
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 70949521089825 0 1 7 11 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 507762988065 0 1 7 2 3 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 141171431523105 0 1 2 3 8 9 4 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_6 G r6_11) (r6_0 G r0_6))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 88477450801185 0 1 6 7 11 4 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 53146076608545 0 1 11 4 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 74109812047905 0 1 10 11 4 9 8 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_0 G r0_6))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 140962806976545 0 1 9 8 3 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 3334884443425 0 1 10 3 2 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 123508378447905 0 1 3 8 9 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 94603507151905 0 1 3 2 11 10 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 158628294385680 1 5 4 9 8 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                      · exact Or.inr (fast10 113295200634145 0 1 5 3 2 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_0 G b0_8))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 151067472379920 1 7 6 3 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_1 G r1_10))
                  · exact Or.inr (fast10 3335486063905 0 1 10 3 2 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · rcases e42 G with r5_6|b5_6
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150841236652065 0 1 9 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e50 G with r6_10|b6_10
                  · rcases e1 G with r0_3|b0_3
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 88443091064865 0 1 6 7 11 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 111051547318305 0 1 7 6 10 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 123146180401185 0 1 7 6 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 70369673582625 0 1 7 11 4 5 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 105842892705825 0 1 8 9 4 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 111601303130145 0 1 7 6 10 11 4 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_3 G r3_9) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 169612560259105 0 1 8 9 3 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 11036040320545 0 1 4 5 3 2 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_8 b8_10 (b10_0 G b0_10))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e37 G with r4_7|b4_7
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 132311719084065 0 1 7 4 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                          · rcases e25 G with r2_9|b2_9
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 132230920077345 0 1 8 9 4 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 434748294945 0 1 7 4 8 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_0 G r0_6))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 123491198579745 0 1 3 2 9 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e59 G with r9_11|b9_11
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 123353759634465 0 1 9 2 3 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 619386796065 0 1 7 4 5 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 149159924741665 0 1 3 4 5 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 169904616911905 0 1 3 2 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 132230920077345 0 1 8 9 4 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 131942351918625 0 1 7 4 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                    · rcases e22 G with r2_6|b2_6
                                      · rcases e58 G with r9_10|b9_10
                                        · exact Or.inl (fast9 76279584325665 0 1 7 11 10 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_0 G r0_6))
                                        · rcases e2 G with r0_4|b0_4
                                          · exact Or.inl (fast9 75867208910625 0 1 7 11 10 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_0 G r0_4))
                                          · exact Or.inr (fast10 113537470596385 0 1 8 9 2 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) (b4_0 G b0_4))
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 132149320876065 0 1 9 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 75881747867425 0 1 8 11 10 3 2 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e59 G with r9_11|b9_11
                                      · rcases e35 G with r3_11|b3_11
                                        · exact Or.inl (fast9 87962700694305 0 1 2 3 11 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_6 (r6_0 G r0_6))
                                        · exact Or.inr (fast10 169612560270625 0 1 8 9 2 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169887435941665 0 1 8 5 4 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 113546061513505 0 1 2 9 8 11 10 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 151075479069985 0 1 4 5 2 9 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e48 G with r6_8|b6_8
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 158692657201185 0 1 6 8 9 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_0 G r0_11))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 167401574694945 0 1 7 9 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_4 G r4_9) (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 158535939029025 0 1 9 4 5 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 76529881522945 0 3 2 11 10 5 4 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 158535939029025 0 1 9 4 5 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 75911557227265 0 3 2 11 10 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e53 G with r7_9|b7_9
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 132286757732385 0 1 5 4 9 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                · exact Or.inr (fast10 185844580517665 0 1 5 4 7 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186334476317185 0 2 3 5 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 185853557420545 0 2 3 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 130395832254480 1 7 4 5 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                          · rcases e25 G with r2_9|b2_9
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 151045997544720 1 7 6 3 2 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_1 G r1_10))
                              · exact Or.inr (fast10 3326896264225 0 1 10 2 3 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 6896014074625 0 3 2 9 8 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e20 G with r2_4|b2_4
                            · rcases e13 G with r1_5|b1_5
                              · exact Or.inl (fast9 148436588647440 1 5 4 2 3 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                              · exact Or.inr (fast10 129779318674465 0 1 5 2 3 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 129779321021185 0 3 2 4 5 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 94577771426305 0 2 3 8 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e10 G with r1_2|b1_2
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 158845143233040 1 2 3 6 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_1 G r1_11))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 106142936543760 1 2 3 6 7 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_1 G r1_8))
                          · rcases e37 G with r4_7|b4_7
                            · rcases e28 G with r3_4|b3_4
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 167606909940240 1 2 3 4 5 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_9 r9_10 (r10_11 G) (r11_1 G r1_11))
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 140740028351265 0 1 2 3 4 5 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 158765731295760 1 2 3 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_1 G r1_11))
                                    · exact Or.inr (fast10 8811818808865 0 1 8 4 5 2 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 6611123406625 0 1 8 7 6 10 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 11010306429985 0 1 8 2 3 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 71022475149345 0 1 7 11 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 7325189423905 0 1 2 3 5 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 11027485180705 0 1 2 3 5 4 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 11027483944225 0 1 4 5 2 3 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
              · rcases e10 G with r1_2|b1_2
                · rcases e9 G with r0_11|b0_11
                  · rcases e18 G with r1_10|b1_10
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 158331913519905 0 1 2 3 6 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_0 G r0_11))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 158880303109665 0 1 7 6 3 2 4 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 r4_9 r9_11 (r11_0 G r0_11))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 158812405777185 0 1 2 3 6 7 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_4 G r4_9) r4_11 (r11_0 G r0_11))
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 158845154771745 0 1 2 3 6 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 92868091851265 0 2 3 10 11 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                        · exact Or.inr (fast10 92803667341825 0 2 3 10 11 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 158812405777185 0 1 2 3 6 7 9 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_4 G r4_9) r4_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 3962231084065 0 1 10 2 3 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 123421884690960 1 2 3 9 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
                      · exact Or.inr (fast10 185844647364385 0 1 5 6 7 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186115554292225 0 2 3 9 8 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e59 G with r9_11|b9_11
                  · rcases e9 G with r0_11|b0_11
                    · rcases e47 G with r5_11|b5_11
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 158330555684385 0 1 7 6 3 2 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 132560749658145 0 1 7 6 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                            · exact Or.inr (fast10 6225678844705 0 1 2 3 10 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 5942248751905 0 1 2 3 10 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                      · exact Or.inr (fast10 111096181572385 0 1 2 3 10 11 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 185853809804065 0 1 2 3 5 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 92803667329825 0 1 2 10 11 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
          · rcases e20 G with r2_4|b2_4
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 53396191602465 0 1 11 7 6 3 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 r4_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 111778793009665 0 2 3 5 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 129787874202625 0 5 4 2 3 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_0 G b0_8))
    · rcases e25 G with r2_9|b2_9
      · rcases e4 G with r0_6|b0_6
        · rcases e16 G with r1_8|b1_8
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 123435370217505 0 1 8 9 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 130032433692705 0 1 8 9 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 57763635947280 1 7 11 10 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 53366126307105 0 1 11 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (fast10 113295202005505 0 2 3 5 4 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_0 G b0_8))
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 76279575512865 0 1 7 11 10 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_0 G r0_6))
            · exact Or.inr (fast10 111338446101025 0 1 8 9 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 113286645625345 0 2 3 5 4 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
      · rcases e4 G with r0_6|b0_6
        · rcases e11 G with r1_3|b1_3
          · rcases e50 G with r6_10|b6_10
            · rcases e16 G with r1_8|b1_8
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 148724349468705 0 1 8 9 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · exact Or.inr (fast10 76457399510785 0 5 4 11 10 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
              · exact Or.inr (fast10 148721843660065 0 1 8 9 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 148658861965825 0 2 9 8 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 148803448026145 0 1 3 2 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 113286645625345 0 2 3 5 4 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))

theorem b910_541 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (_b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (_r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (r6_9 : G.red 6 9) (b0_5 : G.blue 0 5) (r1_7 : G.red 1 7) (b5_10 : G.blue 5 10) (b2_5 : G.blue 2 5) (r4_9 : G.red 4 9) (b3_10 : G.blue 3 10) (b7_8 : G.blue 7 8) (r1_6 : G.red 1 6) (b3_6 : G.blue 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e40 G with r4_10|b4_10
  · rcases e9 G with r0_11|b0_11
    · rcases e6 G with r0_8|b0_8
      · exact Or.inl (fast9 95147535040545 0 1 6 7 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
      · rcases e10 G with r1_2|b1_2
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 167559559594785 0 1 2 3 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e53 G with r7_9|b7_9
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 158692716970785 0 1 2 8 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 158675537117985 0 1 2 3 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e4 G with r0_6|b0_6
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 167470495629345 0 1 6 7 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 130032433692705 0 1 8 9 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 76349637526305 0 1 2 11 10 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 150647146047265 0 1 8 7 6 3 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 70989490041360 1 2 3 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_1 G r1_9))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 165134320730145 0 1 9 6 7 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 158700174508065 0 1 6 7 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 9095037202945 0 2 3 9 8 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 167414973530145 0 1 8 9 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 167402044588065 0 1 6 9 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 129757849080865 0 1 8 2 3 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 517984183585 0 1 4 5 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · rcases e47 G with r5_11|b5_11
              · rcases e18 G with r1_10|b1_10
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 158692716970785 0 1 2 8 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 158675537117985 0 1 2 3 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 158699922849825 0 1 7 6 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 123435370217505 0 1 8 9 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 92909695598625 0 1 7 10 11 5 4 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_6 G r6_9) (r6_0 G r0_6))
                              · exact Or.inr (fast10 6611973478945 0 1 8 4 5 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 129755396741665 0 1 8 4 5 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 70852336300560 1 2 3 11 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                        · exact Or.inr (fast10 76448712897025 0 2 3 11 10 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 3962228991265 0 1 10 5 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 167569568838145 0 2 3 6 7 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
        · rcases e57 G with r8_11|b8_11
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 158846200184865 0 1 6 7 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 132311635525665 0 1 7 6 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
              · exact Or.inr (fast10 8827862401825 0 1 2 3 6 7 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 150664862778145 0 1 2 3 6 7 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
    · rcases e45 G with r5_9|b5_9
      · rcases e10 G with r1_2|b1_2
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 76455559430160 1 6 7 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8))
          · exact Or.inr (fast10 185831516038945 0 1 8 7 6 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 185849232769825 0 1 2 3 6 7 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_5 G b5_8) b5_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186325688922625 0 2 3 6 7 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e59 G with r9_11|b9_11
    · rcases e13 G with r1_5|b1_5
      · rcases e9 G with r0_11|b0_11
        · rcases e10 G with r1_2|b1_2
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 158765731037985 0 1 2 3 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
            · rcases e58 G with r9_10|b9_10
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 167606904767265 0 1 2 3 4 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 r6_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 132561568530465 0 1 5 4 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 165272609882145 0 1 5 4 9 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 7325189681665 0 2 3 4 5 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 9304319537665 0 2 3 6 7 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 8827863384865 0 1 2 3 6 7 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 185844652061185 0 2 3 6 7 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 5525344655905 0 1 5 4 10 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 151141318930945 0 2 3 6 7 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))

theorem b910_542 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (r6_9 : G.red 6 9) (b0_5 : G.blue 0 5) (r1_7 : G.red 1 7) (b5_10 : G.blue 5 10) (b2_5 : G.blue 2 5) (b4_9 : G.blue 4 9) (r3_11 : G.red 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e24 G with r2_8|b2_8
    · rcases e14 G with r1_6|b1_6
      · exact Or.inl (fast9 93012650649360 1 6 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
      · rcases e37 G with r4_7|b4_7
        · exact Or.inl (fast9 57764475183360 2 3 11 10 7 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) r4_6 r6_9 (r9_8 G) (r8_2 G r2_8))
        · exact Or.inr (fast10 443514460705 0 1 6 7 4 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · rcases e9 G with r0_11|b0_11
      · rcases e32 G with r3_8|b3_8
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 165134311917345 0 1 9 6 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 158482263590160 1 9 8 3 2 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_1 G r1_11))
            · rcases e14 G with r1_6|b1_6
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 158772111900705 0 1 6 4 5 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_0 G r0_11))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 132240214351905 0 1 6 9 8 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 162071748575265 0 1 10 7 6 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_0 G r0_11))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 158555277645345 0 1 9 8 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 3743756388385 0 1 10 5 4 9 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 148806276493825 0 2 3 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
              · rcases e52 G with r7_8|b7_8
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 167333878628385 0 1 9 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 10412130437665 0 1 6 7 5 4 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (fast10 434926753825 0 1 6 7 8 9 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_5 (b5_0 G b0_5))
        · rcases e12 G with r1_4|b1_4
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 167471348908065 0 1 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 95178488693520 1 4 2 3 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_1 G r1_9))
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 167497080963105 0 1 4 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e51 G with r6_11|b6_11
                  · rcases e14 G with r1_6|b1_6
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 167488524582945 0 1 4 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 111670273931280 1 4 6 7 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_1 G r1_9))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 88551073185825 0 1 4 5 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 164928153683745 0 1 4 6 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 131943884989200 1 3 2 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7))
                                  · rcases e18 G with r1_10|b1_10
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 132150043410465 0 1 9 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                      · rcases e16 G with r1_8|b1_8
                                        · exact Or.inl (fast9 76456444166160 1 4 5 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                                        · exact Or.inr (fast10 290604808225 0 1 8 9 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 3880061043745 0 1 10 2 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 87963484776225 0 1 4 5 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 123798207751440 1 4 5 6 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                      · exact Or.inr (fast10 509650220065 0 1 3 2 4 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 151075485463585 0 1 3 2 4 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                · exact Or.inr (fast10 581526172705 0 1 3 2 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 131943878583585 0 1 4 6 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e34 G with r3_10|b3_10
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 4987379799585 0 1 7 10 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_3 G r3_10) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 158331121665825 0 1 4 5 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 167349189637665 0 1 9 8 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e13 G with r1_5|b1_5
                                            · exact Or.inl (fast9 167125854746145 0 1 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                            · exact Or.inr (fast10 518234981665 0 1 5 3 2 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 92950078370305 0 2 3 10 11 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 74258379204385 0 1 10 11 5 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                · exact Or.inr (fast10 9241314537985 0 2 3 5 4 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e11 G with r1_3|b1_3
                                · rcases e13 G with r1_5|b1_5
                                  · rcases e16 G with r1_8|b1_8
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 164928153683745 0 1 4 6 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                                      · rcases e53 G with r7_9|b7_9
                                        · exact Or.inl (fast9 167540050624545 0 1 5 4 6 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                                        · exact Or.inr (fast10 92924207898880 2 3 8 10 11 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6))
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 130362258980880 1 5 4 6 7 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_1 G r1_9))
                                      · exact Or.inr (fast10 563809449505 0 1 8 7 6 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 164928153683745 0 1 4 6 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                                      · rcases e16 G with r1_8|b1_8
                                        · exact Or.inl (fast9 148723527094305 0 1 8 9 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                        · rcases e5 G with r0_7|b0_7
                                          · rcases e27 G with r2_11|b2_11
                                            · exact Or.inl (fast9 129743781599265 0 1 4 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                            · rcases e4 G with r0_6|b0_6
                                              · rcases e50 G with r6_10|b6_10
                                                · rcases e33 G with r3_9|b3_9
                                                  · rcases e6 G with r0_8|b0_8
                                                    · exact Or.inl (fast9 76456440901665 0 1 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                                    · rcases e28 G with r3_4|b3_4
                                                      · exact Or.inl (fast9 167471344730145 0 1 4 3 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                                      · exact Or.inr (fast10 93020405397025 0 1 5 10 11 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                                                  · exact Or.inr (fast10 563809449505 0 1 8 7 6 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 167148973722145 0 1 5 4 8 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 517983323425 0 1 5 3 2 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 372205975585 0 1 5 4 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 371383904545 0 1 5 4 9 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 167568159880225 0 1 3 2 4 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                              · exact Or.inr (fast10 3743219517985 0 1 10 5 4 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                    · exact Or.inr (fast10 434926753825 0 1 6 7 8 9 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_5 (b5_0 G b0_5))
                  · exact Or.inr (fast10 93013795283200 2 3 5 10 11 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4))
          · rcases e47 G with r5_11|b5_11
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 132150043410465 0 1 9 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
              · rcases e22 G with r2_6|b2_6
                · rcases e51 G with r6_11|b6_11
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 158691357656865 0 1 7 8 9 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e27 G with r2_11|b2_11
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 158699922849825 0 1 7 6 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 92948310001185 0 1 7 10 11 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) r2_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 165134311913505 0 1 9 6 7 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_0 G r0_11))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 74320768427280 1 7 10 11 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                                · exact Or.inr (fast10 7733780899105 0 1 4 5 2 3 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 131982738806305 0 1 4 5 3 2 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_0 G b0_7))
                      · exact Or.inr (fast10 5526167717665 0 1 4 5 10 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 148462679295265 0 1 4 5 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 5526167713825 0 1 4 5 10 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 130038733445665 0 1 4 9 8 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · rcases e10 G with r1_2|b1_2
        · rcases e30 G with r3_6|b3_6
          · rcases e12 G with r1_4|b1_4
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 70988671169040 1 2 3 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_1 G r1_9))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 71023022518800 1 2 3 11 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 167497080779280 1 2 3 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e50 G with r6_10|b6_10
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 167488524399120 1 2 3 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 167127720210960 1 2 3 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 131943878583585 0 1 4 6 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                              · exact Or.inr (fast10 186333990879745 0 2 6 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e22 G with r2_6|b2_6
                                · rcases e31 G with r3_7|b3_7
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 7186939921185 0 1 2 3 7 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 111051874578960 1 2 3 7 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_1 G r1_4))
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e57 G with r8_11|b8_11
                                          · exact Or.inl (fast9 130396616405520 1 2 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                          · rcases e33 G with r3_9|b3_9
                                            · exact Or.inl (fast9 95177599518480 1 4 6 7 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_1 G r1_9))
                                            · exact Or.inr (fast10 186115554292225 0 2 3 9 8 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 186187372591105 0 7 5 4 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186333940560385 0 2 3 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186333990879745 0 2 6 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 148462679437825 0 2 3 5 4 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 185845252698625 0 2 3 5 4 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185840072422945 0 1 6 7 8 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186113826453025 0 1 4 9 8 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e43 G with r5_7|b5_7
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 87962699711265 0 1 2 3 11 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
              · exact Or.inr (fast10 186332900373505 0 6 3 2 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 76456440902160 1 2 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
              · exact Or.inr (fast10 185832338117665 0 1 8 2 3 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186332866822945 0 1 2 3 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e4 G with r0_6|b0_6
    · rcases e24 G with r2_8|b2_8
      · exact Or.inl (fast9 70949521085985 0 1 7 11 3 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
      · rcases e14 G with r1_6|b1_6
        · rcases e22 G with r2_6|b2_6
          · rcases e9 G with r0_11|b0_11
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 158555277645345 0 1 9 8 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
              · rcases e18 G with r1_10|b1_10
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 158691357656865 0 1 7 8 9 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 158553113724705 0 1 9 8 4 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 70958077466145 0 1 7 11 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e13 G with r1_5|b1_5
                        · rcases e41 G with r4_11|b4_11
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 167125854746145 0 1 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 140739991598625 0 1 5 4 6 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e51 G with r6_11|b6_11
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 71021698962960 1 5 4 11 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                                  · exact Or.inr (fast10 4916283585025 0 2 3 10 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 148462679437825 0 2 3 5 4 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e30 G with r3_6|b3_6
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 158742078588705 0 1 5 4 6 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 140739991598625 0 1 5 4 6 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 74329247545345 0 7 10 11 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 148461259928065 0 2 3 6 7 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 111064641935905 0 1 8 7 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e41 G with r4_11|b4_11
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 158535938049825 0 1 9 5 4 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 158331343229985 0 1 6 2 3 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 158845976462625 0 1 7 3 2 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 167470237251105 0 1 7 6 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 158330588251425 0 1 7 3 2 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 129778144287265 0 1 5 6 7 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 9167342705185 0 1 5 4 9 8 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 94594242222625 0 1 5 4 11 10 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 8068099512865 0 1 5 4 9 8 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 158691357656865 0 1 7 8 9 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 3733409208865 0 1 10 7 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 105777947768865 0 1 9 8 7 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
              · exact Or.inr (fast10 186261998744065 0 2 3 5 4 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e57 G with r8_11|b8_11
            · rcases e18 G with r1_10|b1_10
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 70803500040225 0 1 7 11 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                · rcases e13 G with r1_5|b1_5
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 123147604223265 0 1 5 4 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e9 G with r0_11|b0_11
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 158742078588705 0 1 5 4 6 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 158331909203745 0 1 5 4 6 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_11 (r11_0 G r0_11))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 167125854742305 0 1 5 4 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 141182373199905 0 1 5 4 6 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 70802663289360 1 2 3 11 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                                  · exact Or.inr (fast10 10413690733345 0 1 2 3 5 4 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_0 G b0_7))
                        · exact Or.inr (fast10 186116085057025 0 5 4 9 8 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 7178310726145 0 2 3 6 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 8068250470945 0 1 5 4 9 8 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
              · exact Or.inr (fast10 3879524173345 0 1 10 7 6 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 111631630139905 0 2 6 7 10 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 6087099484705 0 1 6 7 10 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
    · exact Or.inr (fast10 9241062879745 0 2 3 5 4 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))

theorem b910_543 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (_r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (r6_9 : G.red 6 9) (b0_5 : G.blue 0 5) (_r1_7 : G.red 1 7) (b5_10 : G.blue 5 10) (b2_5 : G.blue 2 5) (b4_9 : G.blue 4 9) (b3_11 : G.blue 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · rcases e52 G with r7_8|b7_8
    · rcases e4 G with r0_6|b0_6
      · rcases e10 G with r1_2|b1_2
        · rcases e34 G with r3_10|b3_10
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 57206967916065 0 1 11 10 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 111050833281825 0 1 2 3 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 92940558938145 0 1 3 10 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                · exact Or.inr (fast10 76454719601185 0 1 3 11 10 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 88542516805665 0 1 4 5 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
            · rcases e18 G with r1_10|b1_10
              · rcases e37 G with r4_7|b4_7
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 74218535780385 0 1 10 11 7 4 5 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_0 G r0_6))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 92940559122465 0 1 4 10 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 151004408643600 1 5 4 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_1 G r1_10))
                      · exact Or.inr (fast10 148803440384545 0 1 5 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 151004406362640 1 2 3 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_1 G r1_10))
                  · exact Or.inr (fast10 167569283948800 2 3 6 7 4 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5))
              · exact Or.inr (fast10 144396808264225 0 1 10 8 9 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 95137831666465 0 1 2 3 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
      · rcases e50 G with r6_10|b6_10
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 167560753578000 1 4 5 7 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_1 G r1_11))
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 111705455788065 0 1 4 6 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 132668087887105 0 6 7 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · rcases e53 G with r7_9|b7_9
          · rcases e6 G with r0_8|b0_8
            · rcases e54 G with r7_10|b7_10
              · rcases e10 G with r1_2|b1_2
                · rcases e31 G with r3_7|b3_7
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 589870547745 0 1 2 3 7 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 75894663688705 0 2 3 11 10 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 7178059067905 0 2 3 7 6 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 10411174150945 0 1 2 3 5 4 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_0 G b0_6))
              · exact Or.inr (fast10 9241062879745 0 2 3 5 4 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 74328745465345 0 6 10 11 3 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 76418648584705 0 2 3 11 10 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
    · rcases e14 G with r1_6|b1_6
      · rcases e50 G with r6_10|b6_10
        · rcases e5 G with r0_7|b0_7
          · rcases e22 G with r2_6|b2_6
            · rcases e16 G with r1_8|b1_8
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 148436553000225 0 1 4 6 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 148780188106785 0 1 4 5 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 140739995907105 0 1 3 2 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 148724332365345 0 1 8 9 6 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 148797363597345 0 1 3 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e13 G with r1_5|b1_5
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 148436569961505 0 1 3 2 6 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 148848886428705 0 1 3 2 6 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                    · rcases e30 G with r3_6|b3_6
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 141173813425185 0 1 3 2 8 9 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                        · rcases e18 G with r1_10|b1_10
                                          · rcases e38 G with r4_8|b4_8
                                            · exact Or.inl (fast9 148797363781665 0 1 4 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 148780183729185 0 1 3 2 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                              · rcases e10 G with r1_2|b1_2
                                                · rcases e42 G with r5_6|b5_6
                                                  · rcases e20 G with r2_4|b2_4
                                                    · exact Or.inl (fast9 148436591837985 0 1 2 4 5 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                    · rcases e28 G with r3_4|b3_4
                                                      · exact Or.inl (fast9 140740028351265 0 1 2 3 4 5 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                                      · rcases e37 G with r4_7|b4_7
                                                        · exact Or.inl (fast9 150635044811280 1 2 3 6 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_1 G r1_10))
                                                        · exact Or.inr (fast10 76310842520065 0 2 3 11 10 9 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 76310992925185 0 2 3 11 10 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 167559570080545 0 1 2 3 8 9 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 144396808264225 0 1 10 8 9 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 9304319537665 0 2 3 6 7 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 151002463631905 0 1 5 4 9 8 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                            · exact Or.inr (fast10 93013801972225 0 2 3 10 11 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                        · exact Or.inr (fast10 4916031926785 0 2 3 10 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 76373118433825 0 1 3 11 10 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
              · exact Or.inr (fast10 148721839217185 0 1 8 9 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 57692590055680 2 3 11 10 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
          · exact Or.inr (fast10 76457403953665 0 2 3 11 10 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
        · exact Or.inr (fast10 57756130812160 2 3 11 10 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
      · exact Or.inr (fast10 148456674990625 0 1 6 7 8 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 148730429020705 0 1 4 9 8 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))

theorem b910_544 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (r6_9 : G.red 6 9) (b0_5 : G.blue 0 5) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · rcases e24 G with r2_8|b2_8
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 158482268816400 1 9 8 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_1 G r1_11))
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 53220097431585 0 1 11 7 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
        · rcases e51 G with r6_11|b6_11
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 123368775443745 0 1 9 8 2 3 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
            · rcases e53 G with r7_9|b7_9
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 158482263594000 1 9 8 2 3 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                · rcases e54 G with r7_10|b7_10
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 133264379503905 0 1 9 8 2 3 11 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_6 G r6_11) r6_10 (r10_0 G r0_10))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 105799338719265 0 1 9 6 7 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_0 G r0_8))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 167278071010320 1 9 8 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 57764458471680 2 3 11 10 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_2 G r2_8))
                            · exact Or.inr (fast10 662305265185 0 1 7 6 3 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 11034652271905 0 1 7 6 2 3 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_0 G b0_10))
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 53366134022400 2 3 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8))
                    · exact Or.inr (fast10 4832651418145 0 1 7 10 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 165079332967440 1 9 8 2 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_1 G r1_11))
                · exact Or.inr (fast10 6894237939745 0 1 7 9 8 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 94588945606945 0 1 7 6 11 10 8 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
    · rcases e39 G with r4_9|b4_9
      · rcases e21 G with r2_5|b2_5
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 52777723533345 0 1 11 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
          · rcases e51 G with r6_11|b6_11
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 158480139240720 1 9 8 3 2 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_6 r6_11 (r11_1 G r1_11))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 158480072017680 1 9 8 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_1 G r1_11))
                · rcases e40 G with r4_10|b4_10
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 140946068239905 0 1 9 4 5 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150839256970785 0 1 9 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 158468244080400 1 9 6 7 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_1 G r1_11))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158535906592545 0 1 9 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 185852635670305 0 1 7 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 6619425905185 0 1 7 6 8 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 94588947699745 0 1 7 6 11 10 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
        · rcases e51 G with r6_11|b6_11
          · rcases e1 G with r0_3|b0_3
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 53190033119265 0 1 11 7 6 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 111258779031585 0 1 9 6 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 113455940278305 0 1 9 4 6 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e41 G with r4_11|b4_11
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 53283448461345 0 1 11 4 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 129948670267425 0 1 9 4 5 10 11 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_0 G r0_3))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 105761293504545 0 1 9 4 5 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 88168817006625 0 1 9 4 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                · exact Or.inr (fast10 167569031955745 0 1 7 6 2 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 140960918310945 0 1 9 8 6 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_0 G r0_3))
                            · exact Or.inr (fast10 167156715116065 0 1 7 6 3 2 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 53258752530465 0 1 11 7 6 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 148804253320225 0 1 7 2 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 123353155541025 0 1 9 4 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 129764729853985 0 1 7 6 8 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_0 G b0_5))
            · rcases e48 G with r6_8|b6_8
              · rcases e20 G with r2_4|b2_4
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 105760684603425 0 1 9 6 7 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 106206071051280 1 5 4 2 3 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 57755868668160 2 3 11 10 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e14 G with r1_6|b1_6
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 167331967157520 1 6 9 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 70988063999760 1 6 7 11 5 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_1 G r1_9))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 88580530136865 0 1 6 7 11 3 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 93085637834785 0 1 7 10 11 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 5524462143265 0 1 6 7 10 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 4832653637665 0 1 7 10 8 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                · rcases e54 G with r7_10|b7_10
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 76486506197520 1 2 3 11 10 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_1 G r1_9))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 167333659410465 0 1 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 165135173025825 0 1 9 4 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 167471347925025 0 1 5 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e33 G with r3_9|b3_9
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 165135167538465 0 1 9 3 2 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 167333911068705 0 1 9 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 115657144288545 0 1 9 3 2 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 167333905907745 0 1 9 3 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                        · exact Or.inr (fast10 11034649065505 0 1 7 6 5 4 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 148460717254945 0 1 7 6 5 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                              · rcases e47 G with r5_11|b5_11
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 115657149775905 0 1 9 4 5 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 11584336655905 0 1 7 5 4 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 113902538236705 0 1 2 4 5 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e42 G with r5_6|b5_6
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 57588423532800 2 3 11 10 7 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_2 G r2_6))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 167278043070480 1 9 8 6 5 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_1 G r1_11))
                              · exact Or.inr (fast10 186334476305185 0 1 2 5 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185852702517025 0 1 7 6 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 185852704613665 0 1 7 6 2 3 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 53284530880545 0 1 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e14 G with r1_6|b1_6
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 88550464841505 0 1 6 7 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 141100731889185 0 1 6 8 9 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150976741013025 0 1 6 4 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 106173003167760 1 5 4 6 7 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_1 G r1_9))
                                      · rcases e42 G with r5_6|b5_6
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 106173009703440 1 2 3 6 7 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_1 G r1_9))
                                          · rcases e4 G with r0_6|b0_6
                                            · exact Or.inl (fast9 105759434560545 0 1 9 2 3 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_0 G r0_6))
                                            · rcases e59 G with r9_11|b9_11
                                              · rcases e28 G with r3_4|b3_4
                                                · exact Or.inl (fast9 158469384913680 1 9 2 3 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                                                · exact Or.inr (fast10 8828748120865 0 1 2 3 4 5 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                              · exact Or.inr (fast10 151142588760865 0 1 2 3 5 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                        · rcases e59 G with r9_11|b9_11
                                          · rcases e9 G with r0_11|b0_11
                                            · exact Or.inl (fast9 158742049473825 0 1 6 3 2 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                                            · exact Or.inr (fast10 185852702517025 0 1 7 6 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 151142586664225 0 1 5 3 2 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 11034652268065 0 1 7 6 3 2 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 92402739480865 0 1 7 10 11 4 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 5524462143265 0 1 6 7 10 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 4832653641505 0 1 7 10 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 4832651421985 0 1 7 10 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
              · rcases e47 G with r5_11|b5_11
                · rcases e40 G with r4_10|b4_10
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 113458411733025 0 1 9 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 115656898117665 0 1 9 4 5 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e27 G with r2_11|b2_11
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 165216772235520 2 3 8 9 4 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11))
                            · rcases e37 G with r4_7|b4_7
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 53366701228065 0 1 11 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 70989238383120 1 2 3 11 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_1 G r1_9))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 70989238379280 1 3 2 11 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_1 G r1_9))
                                    · rcases e46 G with r5_10|b5_10
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 59993268691200 2 3 11 7 6 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_2 G r2_9))
                                        · rcases e2 G with r0_4|b0_4
                                          · exact Or.inl (fast9 113457274355745 0 1 9 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                          · exact Or.inr (fast10 434674239265 0 1 7 6 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e20 G with r2_4|b2_4
                                          · rcases e9 G with r0_11|b0_11
                                            · exact Or.inl (fast9 158537242543905 0 1 9 6 7 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                                            · exact Or.inr (fast10 185839820764705 0 1 7 6 8 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 7733783114785 0 1 3 2 4 5 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 111568910025505 0 1 2 5 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                              · rcases e25 G with r2_9|b2_9
                                · rcases e9 G with r0_11|b0_11
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 158675537114145 0 1 3 2 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 11035789898785 0 1 3 2 5 4 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_0 G b0_10))
                                  · exact Or.inr (fast10 185852635674145 0 1 7 4 5 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 11584337635105 0 1 7 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 169347144251425 0 1 7 6 8 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169347145795105 0 1 7 6 8 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_2 G b2_8) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 6619425909025 0 1 7 6 8 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 129764727761185 0 1 7 6 8 10 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 94588947699745 0 1 7 6 11 10 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
      · rcases e51 G with r6_11|b6_11
        · rcases e48 G with r6_8|b6_8
          · rcases e54 G with r7_10|b7_10
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 158480072017680 1 9 8 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_1 G r1_11))
              · rcases e9 G with r0_11|b0_11
                · rcases e30 G with r3_6|b3_6
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 165134311917345 0 1 9 6 7 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 167333872031265 0 1 9 6 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 167333905585185 0 1 9 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 150839356649505 0 1 9 5 4 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 150839319025185 0 1 9 6 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 167333878628385 0 1 9 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 98082138120225 0 1 9 8 11 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) r3_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 111631311373345 0 1 7 2 10 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 148804253320225 0 1 7 2 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 11584338875425 0 1 7 2 3 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 580704097825 0 1 7 6 3 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · rcases e23 G with r2_7|b2_7
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 167278037456400 1 9 8 6 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_1 G r1_11))
                    · exact Or.inr (fast10 185852704609825 0 1 7 6 3 2 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186333672113185 0 1 7 2 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 4832652401185 0 1 7 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 434672998945 0 1 7 6 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 94588947699745 0 1 7 6 11 10 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
  · rcases e38 G with r4_8|b4_8
    · rcases e25 G with r2_9|b2_9
      · rcases e28 G with r3_4|b3_4
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 111671167361280 2 3 4 5 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_2 G r2_9))
          · rcases e51 G with r6_11|b6_11
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 105761288573985 0 1 9 2 3 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 158482263594000 1 9 8 2 3 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                · exact Or.inr (fast10 5524210485025 0 1 7 6 10 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 94588945603105 0 1 7 6 11 10 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 5524208261665 0 1 7 6 10 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 6005247219745 0 1 7 6 10 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_0 G b0_5))
    · exact Or.inr (fast10 5524209244705 0 1 7 6 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_545 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (r6_9 : G.red 6 9) (b0_5 : G.blue 0 5) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · rcases e42 G with r5_6|b5_6
    · rcases e50 G with r6_10|b6_10
      · rcases e37 G with r4_7|b4_7
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 158482263590160 1 9 8 3 2 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_1 G r1_11))
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 52777722550305 0 1 11 7 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
            · rcases e53 G with r7_9|b7_9
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 158482269799440 1 9 8 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                · rcases e48 G with r6_8|b6_8
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 167263261259280 1 9 6 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 94765358579745 0 1 9 7 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 167278043070480 1 9 8 6 5 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_1 G r1_11))
                          · exact Or.inr (fast10 92394151896865 0 1 7 10 11 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 87996172494625 0 1 7 6 11 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 113457274355745 0 1 9 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · exact Or.inr (fast10 129764729454625 0 1 7 6 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 150655450773025 0 1 7 6 8 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
              · rcases e40 G with r4_10|b4_10
                · rcases e2 G with r0_4|b0_4
                  · rcases e22 G with r2_6|b2_6
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 53220097984545 0 1 11 7 6 9 8 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_0 G r0_4))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 53190033242145 0 1 11 7 6 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 113457274355745 0 1 9 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 150930261571105 0 1 7 9 8 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                    · exact Or.inr (fast10 131980932965665 0 1 7 6 2 3 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_0 G b0_5))
                  · exact Or.inr (fast10 130039540252705 0 1 7 9 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 132238564483105 0 1 7 9 8 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 148460650404385 0 1 7 4 5 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · rcases e33 G with r3_9|b3_9
        · exact Or.inl (fast9 158469384909840 1 9 3 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_1 G r1_11))
        · exact Or.inr (fast10 111639967854625 0 1 7 6 10 11 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
    · exact Or.inr (fast10 148460717251105 0 1 7 6 5 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · rcases e50 G with r6_10|b6_10
    · rcases e52 G with r7_8|b7_8
      · rcases e22 G with r2_6|b2_6
        · rcases e37 G with r4_7|b4_7
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 167277289078800 1 9 8 7 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_1 G r1_11))
            · exact Or.inr (fast10 148460717251105 0 1 7 6 5 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 148460650404385 0 1 7 4 5 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 131980932965665 0 1 7 6 2 3 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_0 G b0_5))
      · exact Or.inr (fast10 111068670687265 0 1 7 8 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 111051557926945 0 1 7 6 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))

theorem b910_546 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (b6_9 : G.blue 6 9) (r0_7 : G.red 0 7) (r1_10 : G.red 1 10) (r4_11 : G.red 4 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e21 G with r2_5|b2_5
  · rcases e24 G with r2_8|b2_8
    · exact Or.inl (fast9 225895187745 0 1 9 8 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
    · rcases e33 G with r3_9|b3_9
      · exact Or.inl (fast9 208715334945 0 1 9 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
      · rcases e34 G with r3_10|b3_10
        · exact Or.inl (fast9 3301091788065 0 1 10 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
        · rcases e37 G with r4_7|b4_7
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 225762104865 0 1 9 8 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_0 G r0_7))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 73668629010465 0 1 10 11 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
              · rcases e51 G with r6_11|b6_11
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 140740027364385 0 1 3 2 5 4 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_11 (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 123354016515105 0 1 9 2 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 140963334193185 0 1 9 8 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 73669701633825 0 1 10 11 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_0 G r0_7))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 73669835949345 0 1 10 11 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 167569306696225 0 1 3 7 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 73669786601505 0 1 10 11 6 4 5 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_0 G r0_7))
                          · exact Or.inr (fast10 516849021985 0 1 3 2 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 73669701633825 0 1 10 11 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_0 G r0_7))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 130019802415185 0 5 4 9 1 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_1 G r1_9) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 167569317179425 0 1 3 7 6 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                      · exact Or.inr (fast10 92947394017825 0 1 3 10 11 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                · rcases e15 G with r1_7|b1_7
                  · rcases e2 G with r0_4|b0_4
                    · rcases e40 G with r4_10|b4_10
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 3301090555425 0 1 10 4 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 148659908247585 0 1 9 8 6 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 144038444693025 0 1 10 4 5 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 73669701633825 0 1 10 11 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_0 G r0_7))
                                · rcases e13 G with r1_5|b1_5
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 148436491318305 0 1 3 2 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                    · rcases e23 G with r2_7|b2_7
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 148642649736225 0 1 9 2 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 113903690332705 0 1 3 7 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 130041274972705 0 1 3 9 8 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 132302276434465 0 1 5 8 9 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 131962975263265 0 1 4 5 8 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_6 G b6_8) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e23 G with r2_7|b2_7
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 140739960141345 0 1 6 4 5 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 73669584160545 0 1 10 11 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 167422294700545 0 2 3 9 8 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                          · exact Or.inr (fast10 148660249043200 2 3 9 8 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                        · exact Or.inr (fast10 9092502886945 0 1 6 9 8 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 92874483577345 0 2 3 10 11 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 95147282954785 0 1 7 6 11 10 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 73669835949345 0 1 10 11 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
            · exact Or.inr (fast10 186334307426560 2 3 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
  · rcases e9 G with r0_11|b0_11
    · rcases e38 G with r4_8|b4_8
      · exact Or.inl (fast9 167560146583665 0 7 6 4 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e31 G with r3_7|b3_7
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 167560096003185 0 7 3 2 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9) r1_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 158554741297185 0 1 9 8 3 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 158537561429025 0 1 9 2 3 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
              · rcases e47 G with r5_11|b5_11
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 161629937882145 0 1 10 2 3 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 158537817096225 0 1 9 5 4 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_0 G r0_11))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 158330589234465 0 1 7 3 2 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 73669829678625 0 1 10 11 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 140963334193185 0 1 9 8 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 158331126104865 0 1 2 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 150840416796705 0 1 9 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 150634790940705 0 1 5 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e4 G with r0_6|b0_6
                                        · rcases e6 G with r0_8|b0_8
                                          · exact Or.inl (fast9 95146448453745 0 6 4 5 11 10 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_8 G) (r8_0 G r0_8))
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 111051638587425 0 1 7 3 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                                            · rcases e51 G with r6_11|b6_11
                                              · rcases e28 G with r3_4|b3_4
                                                · exact Or.inl (fast9 73669583204385 0 1 10 11 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_0 G r0_6))
                                                · exact Or.inr (fast10 526291125025 0 1 2 3 4 5 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_8 (b8_0 G b0_8))
                                              · exact Or.inr (fast10 111714364310305 0 1 2 3 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 582409929505 0 1 2 3 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 88186825408545 0 1 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 158331126104865 0 1 2 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                  · rcases e37 G with r4_7|b4_7
                                    · rcases e43 G with r5_7|b5_7
                                      · rcases e52 G with r7_8|b7_8
                                        · exact Or.inl (fast9 158554464387105 0 1 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 158537284534305 0 1 9 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 169702754566945 0 1 2 3 9 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 11585260110625 0 1 2 3 5 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169841629856545 0 1 2 4 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 b4_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 378836326945 0 1 7 6 9 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 140963334193185 0 1 9 8 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e23 G with r2_7|b2_7
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 158537452307745 0 1 9 3 2 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                              · rcases e13 G with r1_5|b1_5
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 167127465357345 0 1 5 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 70370727401505 0 1 5 11 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                    · rcases e54 G with r7_10|b7_10
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 95146951770225 0 7 4 5 11 10 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e12 G with r1_4|b1_4
                                          · rcases e30 G with r3_6|b3_6
                                            · exact Or.inl (fast9 167127713797665 0 1 4 6 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 167127713801505 0 1 4 6 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e52 G with r7_8|b7_8
                                                · exact Or.inl (fast9 158554464387105 0 1 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                · rcases e10 G with r1_2|b1_2
                                                  · exact Or.inl (fast9 158331126104865 0 1 2 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                  · rcases e58 G with r9_10|b9_10
                                                    · exact Or.inl (fast9 162935331029025 0 1 9 10 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                    · exact Or.inr (fast10 95084536152865 0 1 2 3 11 10 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) b7_8 (b8_0 G b0_8))
                                          · exact Or.inr (fast10 167568153486625 0 1 4 5 2 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 57691454644480 2 3 11 10 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
                                · exact Or.inr (fast10 151066888141345 0 1 5 4 8 9 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                            · exact Or.inr (fast10 169621738389760 2 7 6 9 8 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_2 G b2_10))
                          · exact Or.inr (fast10 151003332639265 0 1 7 6 9 8 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                      · exact Or.inr (fast10 57885579485440 2 3 11 10 8 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_2 G b2_9))
                · rcases e15 G with r1_7|b1_7
                  · rcases e8 G with r0_10|b0_10
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 150841235669025 0 1 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 161629937882145 0 1 10 2 3 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 150635022673185 0 1 6 4 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e37 G with r4_7|b4_7
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 150857874604065 0 1 9 8 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 150840694751265 0 1 9 3 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169558137053440 2 3 9 6 7 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
                              · exact Or.inr (fast10 76375662403840 2 3 5 11 10 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4))
                          · exact Or.inr (fast10 150929503816225 0 1 6 9 8 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e43 G with r5_7|b5_7
                        · rcases e23 G with r2_7|b2_7
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 158331343226145 0 1 6 3 2 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 169694233833985 0 2 3 6 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169695039128065 0 2 7 6 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169687556043265 0 2 3 8 9 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169621202171425 0 1 6 9 8 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 370248489505 0 1 7 6 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · rcases e13 G with r1_5|b1_5
          · rcases e59 G with r9_11|b9_11
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 141246797709345 0 1 5 4 6 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 151114722050145 0 7 6 4 5 1 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e27 G with r2_11|b2_11
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 158330267138145 0 7 6 4 5 1 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 443549235745 0 1 3 7 6 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 158910087692385 0 7 6 4 5 1 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 169614248015905 0 1 8 9 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 113628538282240 2 3 7 6 9 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
          · exact Or.inr (fast10 436060068385 0 1 5 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · rcases e43 G with r5_7|b5_7
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 150785369636880 1 9 8 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_1 G r1_10))
        · rcases e31 G with r3_7|b3_7
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 158481616753680 1 9 8 2 3 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_1 G r1_11))
            · rcases e40 G with r4_10|b4_10
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 167264555320080 1 9 2 3 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 167277440221200 1 9 8 3 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 148659924959265 0 1 9 8 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 148436569961505 0 1 3 2 6 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e13 G with r1_5|b1_5
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 5500083581985 0 1 3 2 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 95660062159905 0 1 3 2 11 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_4 G r4_11) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                · rcases e15 G with r1_7|b1_7
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 95883400445985 0 1 9 8 11 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_4 G r4_11) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 131942625718305 0 1 3 7 5 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 186040843597825 0 6 9 8 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 185852704613665 0 1 7 6 2 3 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186332964996385 0 1 5 3 2 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e46 G with r5_10|b5_10
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 3888392896545 0 1 10 5 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 6805649655585 0 1 9 4 5 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
                                · exact Or.inr (fast10 186324275771425 0 1 3 5 4 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186186841142305 0 1 3 2 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186332866819105 0 1 3 2 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e10 G with r1_2|b1_2
                        · rcases e2 G with r0_4|b0_4
                          · rcases e13 G with r1_5|b1_5
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 94560419350305 0 1 5 4 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 111053099189025 0 1 2 3 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_0 G r0_7))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 95211909231120 1 2 3 7 11 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_9 G) (r9_1 G r1_9))
                                  · exact Or.inr (fast10 186324409987585 0 2 3 5 4 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186324408620065 0 1 5 2 3 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186324408751105 0 4 5 2 3 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186324410712865 0 1 2 3 5 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 185847668499745 0 1 4 5 2 3 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_6 G b6_8) b6_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e30 G with r3_6|b3_6
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 73669796001825 0 1 10 11 4 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_3 G r3_6) (r3_2 G) r2_7 (r7_0 G r0_7))
                  · exact Or.inr (fast10 186187712561665 0 2 7 6 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186186907267585 0 2 3 6 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e46 G with r5_10|b5_10
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 148659830587425 0 1 9 8 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
              · rcases e10 G with r1_2|b1_2
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 5500115043105 0 1 2 3 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 76075017633825 0 1 9 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 113628538282240 2 3 7 6 9 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
                · exact Or.inr (fast10 186334304027425 0 1 2 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186261012754945 0 2 3 7 6 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186334308217345 0 2 3 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_547 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (b6_9 : G.blue 6 9) (_r0_7 : G.red 0 7) (r1_10 : G.red 1 10) (b4_11 : G.blue 4 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e23 G with r2_7|b2_7
  · rcases e4 G with r0_6|b0_6
    · rcases e28 G with r3_4|b3_4
      · exact Or.inl (fast9 73668772787745 0 1 10 11 7 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_4 r4_6 (r6_0 G r0_6))
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 73668780099105 0 1 10 11 7 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
        · rcases e43 G with r5_7|b5_7
          · rcases e31 G with r3_7|b3_7
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 225107791905 0 1 9 8 3 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e14 G with r1_6|b1_6
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 225107772705 0 1 9 8 2 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 3300304373025 0 1 10 3 2 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 73669048534305 0 1 10 11 2 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e54 G with r7_10|b7_10
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 207927919905 0 1 9 3 2 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                            · rcases e13 G with r1_5|b1_5
                              · rcases e37 G with r4_7|b4_7
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 73669309650465 0 1 10 11 3 2 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_4 G r4_7) r4_6 (r6_0 G r0_6))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 3300304376865 0 1 10 2 3 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                                    · rcases e16 G with r1_8|b1_8
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 289793402145 0 1 8 9 2 3 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 (r6_0 G r0_6))
                                        · rcases e52 G with r7_8|b7_8
                                          · rcases e58 G with r9_10|b9_10
                                            · exact Or.inl (fast9 5787090419745 0 1 8 9 10 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                                            · rcases e11 G with r1_3|b1_3
                                              · rcases e59 G with r9_11|b9_11
                                                · exact Or.inl (fast9 88250462502945 0 1 8 9 11 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                · rcases e45 G with r5_9|b5_9
                                                  · exact Or.inl (fast9 435024310305 0 1 3 7 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                  · rcases e12 G with r1_4|b1_4
                                                    · rcases e46 G with r5_10|b5_10
                                                      · exact Or.inl (fast9 6598570816545 0 1 3 2 7 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                      · rcases e47 G with r5_11|b5_11
                                                        · exact Or.inl (fast9 105554617316385 0 1 3 2 7 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                        · rcases e57 G with r8_11|b8_11
                                                          · exact Or.inl (fast9 75880956690465 0 1 8 11 10 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                          · rcases e10 G with r1_2|b1_2
                                                            · rcases e50 G with r6_10|b6_10
                                                              · exact Or.inl (fast9 167126964253200 1 2 3 7 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_1 G r1_11))
                                                              · rcases e53 G with r7_9|b7_9
                                                                · rcases e51 G with r6_11|b6_11
                                                                  · exact Or.inl (fast9 150634289836560 1 2 3 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_1 G r1_10))
                                                                  · rcases e2 G with r0_4|b0_4
                                                                    · rcases e6 G with r0_8|b0_8
                                                                      · exact Or.inl (fast9 590292870465 0 4 5 1 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                                                      · exact Or.inr (fast10 130403936776705 0 2 3 4 5 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_0 G b0_8))
                                                                    · exact Or.inr (fast10 148794957771265 0 2 3 8 9 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                                · exact Or.inr (fast10 186253274456320 2 3 4 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                                                            · rcases e7 G with r0_9|b0_9
                                                              · rcases e8 G with r0_10|b0_10
                                                                · exact Or.inl (fast9 150772516192305 0 9 1 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_1 G r1_9) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                                                · exact Or.inr (fast10 169904617898785 0 1 2 3 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                                              · exact Or.inr (fast10 167843033596705 0 1 2 3 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                                    · exact Or.inr (fast10 167632577976865 0 1 4 5 3 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 167632579082785 0 1 3 4 5 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 95277561422080 2 3 5 4 11 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_2 G b2_9))
                                      · exact Or.inr (fast10 150920862587425 0 1 8 9 3 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                · exact Or.inr (fast10 186334307426560 2 3 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                              · exact Or.inr (fast10 167568152484385 0 1 5 4 3 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                          · exact Or.inr (fast10 186253526114560 2 3 4 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                        · exact Or.inr (fast10 370249595425 0 1 7 6 9 8 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                · exact Or.inr (fast10 130038775716385 0 1 6 9 8 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 148804320436480 2 3 7 6 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
          · exact Or.inr (fast10 76375669285120 2 3 4 11 10 8 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5))
    · exact Or.inr (fast10 113902704996865 0 2 3 5 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
  · exact Or.inr (fast10 95140659339520 2 3 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))

theorem b910_548 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (_r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (b6_9 : G.blue 6 9) (r0_7 : G.red 0 7) (b1_10 : G.blue 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · rcases e43 G with r5_7|b5_7
    · rcases e24 G with r2_8|b2_8
      · exact Or.inl (fast9 225763091745 0 1 9 8 2 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_0 G r0_7))
      · rcases e51 G with r6_11|b6_11
        · rcases e54 G with r7_10|b7_10
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 158482018156560 1 9 8 3 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_1 G r1_11))
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 158469133255440 1 9 2 3 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_1 G r1_11))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 132167250542625 0 1 9 8 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                · rcases e59 G with r9_11|b9_11
                  · rcases e35 G with r3_11|b3_11
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 131943912260385 0 1 2 3 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 70577208840225 0 1 9 11 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 70577324193825 0 1 9 11 5 4 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_0 G r0_7))
                            · exact Or.inr (fast10 113902705722145 0 1 2 3 5 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                          · exact Or.inr (fast10 3318305093665 0 1 10 8 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 74320120863265 0 1 10 11 3 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · exact Or.inr (fast10 74036655135265 0 1 10 11 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 3742082570785 0 1 10 7 6 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 74109753006625 0 1 10 11 6 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 3661300275745 0 1 10 8 9 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
  · rcases e50 G with r6_10|b6_10
    · rcases e43 G with r5_7|b5_7
      · rcases e59 G with r9_11|b9_11
        · exact Or.inl (fast9 76074986176545 0 1 9 11 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
        · exact Or.inr (fast10 74036654152225 0 1 10 11 9 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 3661300275745 0 1 10 8 9 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 3667977083425 0 1 10 6 9 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_549 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (r1_11 : G.red 1 11) (b5_8 : G.blue 5 8) (b6_9 : G.blue 6 9) (b0_7 : G.blue 0 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e40 G with r4_10|b4_10
  · rcases e28 G with r3_4|b3_4
    · rcases e47 G with r5_11|b5_11
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 158482263594000 1 9 8 2 3 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_1 G r1_11))
        · rcases e18 G with r1_10|b1_10
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 150784582221840 1 9 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10))
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 115600461922320 1 9 8 6 7 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_1 G r1_10))
              · rcases e27 G with r2_11|b2_11
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 115599052653840 1 9 8 3 2 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_1 G r1_10))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 123146181384225 0 1 7 6 4 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 150772512015120 1 9 2 3 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e13 G with r1_5|b1_5
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 158331942753825 0 1 5 4 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 106173003171600 1 5 4 6 7 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_1 G r1_9))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 167126640191265 0 1 7 6 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e41 G with r4_11|b4_11
                                      · rcases e11 G with r1_3|b1_3
                                        · rcases e2 G with r0_4|b0_4
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (fast9 158331126101025 0 1 3 2 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                            · rcases e21 G with r2_5|b2_5
                                              · exact Or.inl (fast9 158331944973345 0 1 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                              · rcases e50 G with r6_10|b6_10
                                                · exact Or.inl (fast9 96758751900705 0 1 3 2 11 7 6 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                                · rcases e16 G with r1_8|b1_8
                                                  · rcases e39 G with r4_9|b4_9
                                                    · exact Or.inl (fast9 70958598005520 1 3 2 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_1 G r1_8))
                                                    · exact Or.inr (fast10 9241314537985 0 2 3 5 4 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                                  · rcases e46 G with r5_10|b5_10
                                                    · exact Or.inl (fast9 80265800524560 1 3 2 11 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_1 G r1_10))
                                                    · exact Or.inr (fast10 9086698546465 0 1 8 9 2 3 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 7179728995585 0 4 5 3 2 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                        · rcases e57 G with r8_11|b8_11
                                          · exact Or.inl (fast9 123798724826640 1 7 6 4 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                          · exact Or.inr (fast10 111633330353185 0 1 3 2 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 113286897283585 0 2 3 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 591216727585 0 1 4 5 3 2 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 163828105377825 0 1 7 6 10 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 9241313166625 0 1 5 3 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 150633684756240 1 7 6 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
                            · exact Or.inr (fast10 186333452588545 0 7 6 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e46 G with r5_10|b5_10
                        · rcases e39 G with r4_9|b4_9
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 129948536051745 0 1 9 4 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 123353759503905 0 1 9 4 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                              · rcases e41 G with r4_11|b4_11
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 105761288570145 0 1 9 3 2 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · rcases e9 G with r0_11|b0_11
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 167331933606945 0 1 9 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e12 G with r1_4|b1_4
                                        · rcases e38 G with r4_8|b4_8
                                          · rcases e51 G with r6_11|b6_11
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 158536990881825 0 1 9 7 6 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
                                              · rcases e23 G with r2_7|b2_7
                                                · exact Or.inl (fast9 158537846380065 0 1 9 4 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                                · rcases e31 G with r3_7|b3_7
                                                  · exact Or.inl (fast9 158537527621665 0 1 9 4 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
                                                  · rcases e22 G with r2_6|b2_6
                                                    · exact Or.inl (fast9 158538098038305 0 1 9 4 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                                    · rcases e37 G with r4_7|b4_7
                                                      · rcases e30 G with r3_6|b3_6
                                                        · exact Or.inl (fast9 158537275963425 0 1 9 4 7 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_0 G r0_11))
                                                        · rcases e50 G with r6_10|b6_10
                                                          · exact Or.inl (fast9 165135173025825 0 1 9 4 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                                          · rcases e57 G with r8_11|b8_11
                                                            · exact Or.inl (fast9 80414681556240 1 9 8 11 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_1 G r1_10))
                                                            · exact Or.inr (fast10 151076447736865 0 1 7 2 3 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                                      · exact Or.inr (fast10 653813638945 0 1 7 4 5 3 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 94588945603105 0 1 7 6 11 10 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 370248489505 0 1 7 6 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 582660347425 0 1 4 5 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 186196294657825 0 1 7 6 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 129764729331745 0 1 7 6 8 10 11 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                          · exact Or.inr (fast10 434672998945 0 1 7 6 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 8066829425185 0 1 7 6 9 8 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 370249729825 0 1 7 6 9 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                · rcases e8 G with r0_10|b0_10
                  · rcases e11 G with r1_3|b1_3
                    · rcases e39 G with r4_9|b4_9
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 150633184637985 0 1 3 2 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 115450070971425 0 1 3 2 7 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 150976698135585 0 1 3 2 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 150993878003745 0 1 3 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 150635075027025 0 5 4 3 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_1 G r1_3) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 148435773960225 0 1 3 4 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 150932180461345 0 1 6 9 8 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                · exact Or.inr (fast10 95140658033665 0 5 3 2 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 591216727585 0 1 4 5 3 2 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                      · exact Or.inr (fast10 186197405344000 2 3 5 4 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11))
                    · exact Or.inr (fast10 95140655936545 0 1 3 2 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 169621736945665 0 7 6 9 8 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e26 G with r2_10|b2_10
            · rcases e12 G with r1_4|b1_4
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 76519140652560 1 4 5 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e59 G with r9_11|b9_11
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 111705388626960 1 4 3 2 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 129744670770465 0 1 4 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 113251107182625 0 1 4 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                          · rcases e43 G with r5_7|b5_7
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 74321847517200 1 4 10 11 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 129744529212705 0 1 4 3 2 10 11 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_0 G r0_5))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 133042354194465 0 1 4 5 7 6 11 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_2 G r2_11) r2_10 (r10_0 G r0_10))
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e54 G with r7_10|b7_10
                                          · rcases e33 G with r3_9|b3_9
                                            · exact Or.inl (fast9 106172752496400 1 4 5 7 6 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_1 G r1_9))
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 113869333858320 1 4 5 7 6 11 10 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_1 G r1_9))
                                              · rcases e11 G with r1_3|b1_3
                                                · exact Or.inl (fast9 162729740804880 1 3 2 10 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_1 G r1_11))
                                                · rcases e37 G with r4_7|b4_7
                                                  · rcases e2 G with r0_4|b0_4
                                                    · exact Or.inl (fast9 88186288668705 0 1 9 8 11 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_5 G r5_11) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                                    · exact Or.inr (fast10 379946939425 0 1 3 2 9 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 436067709985 0 1 3 2 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 3742084667425 0 1 10 7 6 9 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 149053705946640 1 4 5 7 6 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                                          · exact Or.inr (fast10 73691595569185 0 1 10 11 8 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 73704481514785 0 1 10 11 2 3 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 b5_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 73699048855585 0 1 10 11 6 7 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
                            · exact Or.inr (fast10 3661300275745 0 1 10 8 9 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 73708624771105 0 1 10 11 4 5 3 2 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_0 G b0_7))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e2 G with r0_4|b0_4
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 123370344087585 0 1 9 8 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 111052562445345 0 1 3 2 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 130316438090785 0 1 3 2 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 74036656375585 0 1 10 11 9 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 3661300275745 0 1 10 8 9 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 582660347425 0 1 4 5 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 3881197130785 0 1 10 2 3 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 95140660130305 0 2 3 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
    · rcases e23 G with r2_7|b2_7
      · rcases e47 G with r5_11|b5_11
        · rcases e10 G with r1_2|b1_2
          · rcases e18 G with r1_10|b1_10
            · rcases e51 G with r6_11|b6_11
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 108853535741985 0 1 10 4 5 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 10047657100560 1 9 8 3 2 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_1 G r1_10))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 88614644417040 1 2 7 6 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167126932783905 0 1 2 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 162729991483920 1 2 3 10 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                          · exact Or.inr (fast10 186114412806145 0 7 6 9 8 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 7179731218945 0 2 3 4 5 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 148462680420865 0 2 3 4 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
            · rcases e35 G with r3_11|b3_11
              · rcases e59 G with r9_11|b9_11
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 87962668253985 0 1 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 71021702296080 1 2 3 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 70988671169040 1 2 3 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_1 G r1_9))
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 123799016374800 1 2 7 6 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                          · exact Or.inr (fast10 74101078661665 0 1 10 11 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 3881197130785 0 1 10 2 3 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 74036654152225 0 1 10 11 9 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 74249941307425 0 1 10 11 3 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 582662570785 0 1 2 3 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 95140660130305 0 2 3 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
      · rcases e3 G with r0_5|b0_5
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 88186006536225 0 1 9 8 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 92566873178145 0 1 9 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · exact Or.inr (fast10 113823768060160 2 3 4 5 8 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
        · rcases e18 G with r1_10|b1_10
          · rcases e47 G with r5_11|b5_11
            · rcases e8 G with r0_10|b0_10
              · rcases e11 G with r1_3|b1_3
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 97858263462945 0 1 3 2 11 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_0 G r0_10))
                  · exact Or.inr (fast10 95140658033665 0 5 3 2 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 509361797665 0 1 3 4 5 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · exact Or.inr (fast10 11585257161985 0 5 4 3 2 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 95140660130305 0 2 3 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 3661302372385 0 1 10 8 9 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_0 G b0_5))
  · exact Or.inr (fast10 7179730235905 0 2 3 5 4 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))

theorem b910_550 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (b1_11 : G.blue 1 11) (r4_9 : G.red 4 9) (r5_7 : G.red 5 7) (r6_9 : G.red 6 9) (b0_10 : G.blue 0 10) (r0_3 : G.red 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · exact Or.inl (fast9 132149169917985 0 1 9 4 5 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
  · rcases e27 G with r2_11|b2_11
    · exact Or.inl (fast9 123353076897825 0 1 9 4 5 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
    · rcases e26 G with r2_10|b2_10
      · exact Or.inl (fast9 113457265416225 0 1 9 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
      · rcases e38 G with r4_8|b4_8
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 208111245345 0 1 9 6 4 5 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
          · rcases e4 G with r0_6|b0_6
            · rcases e12 G with r1_4|b1_4
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 141100245553185 0 1 4 8 9 6 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
                · rcases e45 G with r5_9|b5_9
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 106134434414625 0 1 4 5 7 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 443728238625 0 1 4 5 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 413733722145 0 1 4 6 7 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 74218534797345 0 1 10 11 7 5 4 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_6 G r6_9) (r6_0 G r0_6))
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 113800951037985 0 1 4 5 7 11 10 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_0 G r0_6))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 129950833508385 0 1 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 59734414039585 0 1 11 8 9 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 362797043745 0 1 4 8 9 5 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                        · exact Or.inr (fast10 64362064663585 0 1 11 2 3 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 207574505505 0 1 9 6 7 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                    · exact Or.inr (fast10 64360092681505 0 1 11 3 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 140962863317025 0 1 9 8 4 5 7 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 r7_11 (r11_6 G r6_11) (r6_0 G r0_6))
                · exact Or.inr (fast10 169326808356385 0 1 4 5 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e12 G with r1_4|b1_4
              · rcases e44 G with r5_8|b5_8
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 581236396065 0 1 4 6 7 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                  · exact Or.inr (fast10 57610980063265 0 1 11 10 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 57198669494305 0 1 11 10 8 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 129744960182305 0 1 4 5 3 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e58 G with r9_10|b9_10
          · rcases e14 G with r1_6|b1_6
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 132561537073185 0 1 6 4 5 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
              · exact Or.inr (fast10 57900462007585 0 1 11 10 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 208111245345 0 1 9 6 4 5 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
              · exact Or.inr (fast10 11034902947105 0 1 6 7 2 3 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 64424516211745 0 1 11 2 3 5 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_0 G b0_10))

theorem b910_551 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (b1_11 : G.blue 1 11) (r4_9 : G.red 4 9) (r5_7 : G.red 5 7) (r6_9 : G.red 6 9) (b0_10 : G.blue 0 10) (_b0_3 : G.blue 0 3) (r2_9 : G.red 2 9) (b3_10 : G.blue 3 10) (r6_8 : G.red 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · exact Or.inl (fast9 150785369636880 1 9 8 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_1 G r1_10))
  · rcases e9 G with r0_11|b0_11
    · exact Or.inl (fast9 158555251802145 0 1 9 8 6 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_0 G r0_11))
    · rcases e26 G with r2_10|b2_10
      · exact Or.inl (fast9 150785369637120 2 9 8 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10))
      · rcases e12 G with r1_4|b1_4
        · rcases e35 G with r3_11|b3_11
          · exact Or.inl (fast9 53430589989120 2 3 11 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9))
          · rcases e22 G with r2_6|b2_6
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 92979183355920 1 4 5 10 11 7 6 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_1 G r1_9))
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 653995963920 1 4 5 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e4 G with r0_6|b0_6
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 106070009905185 0 1 4 5 7 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e20 G with r2_4|b2_4
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 551253403425 0 1 4 5 7 3 2 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_0 G r0_6))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 132149320876065 0 1 9 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                            · exact Or.inr (fast10 59672245606945 0 1 11 9 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 179873234908705 0 1 10 5 4 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 179873237128225 0 1 10 2 3 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e37 G with r4_7|b4_7
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 654029510160 1 4 5 7 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 654568596240 1 3 2 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                            · rcases e2 G with r0_4|b0_4
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 92566863808545 0 1 9 10 11 7 6 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_0 G r0_4))
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 225072187425 0 1 9 8 5 7 6 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_0 G r0_4))
                                  · exact Or.inr (fast10 57546562895905 0 1 11 10 9 8 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_0 G b0_6))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 95074624078080 2 4 5 7 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                                · rcases e52 G with r7_8|b7_8
                                  · rcases e44 G with r5_8|b5_8
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 517100274465 0 1 2 4 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                        · rcases e6 G with r0_8|b0_8
                                          · exact Or.inl (fast9 590144078625 0 1 2 4 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                          · rcases e27 G with r2_11|b2_11
                                            · exact Or.inl (fast9 53430558523920 1 2 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                                            · exact Or.inr (fast10 62079467410465 0 1 11 2 3 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 92361563735905 0 4 5 10 11 1 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 59889034085665 0 1 11 3 2 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 59891607684385 0 1 11 3 2 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 57177196102945 0 1 11 10 2 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 59376219473185 0 1 11 3 2 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 59956032193825 0 1 11 3 2 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
            · rcases e53 G with r7_9|b7_9
              · rcases e37 G with r4_7|b4_7
                · rcases e5 G with r0_7|b0_7
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 346122826785 0 1 3 2 9 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 148642717827105 0 1 9 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 509356495905 0 1 4 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 582337385505 0 1 4 2 3 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 148870344671265 0 1 4 6 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 436274956065 0 1 4 6 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                                  · exact Or.inr (fast10 57546270341665 0 1 11 10 9 8 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                · exact Or.inr (fast10 186398980191265 0 1 3 2 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 436274956065 0 1 4 6 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                          · exact Or.inr (fast10 185818631583265 0 1 3 7 6 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e59 G with r9_11|b9_11
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 92949115502625 0 1 4 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 92773568151585 0 1 4 10 11 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 93013540020480 2 3 4 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
                            · rcases e13 G with r1_5|b1_5
                              · exact Or.inl (fast9 74038920740880 1 4 10 11 9 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_1 G r1_5))
                              · exact Or.inr (fast10 113252536440865 0 1 5 4 3 11 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 109215263782945 0 1 10 8 9 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 57177446643745 0 1 11 10 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 73669584312865 0 1 10 11 3 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
              · exact Or.inr (fast10 179582900672545 0 1 10 8 9 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
        · rcases e4 G with r0_6|b0_6
          · rcases e44 G with r5_8|b5_8
            · rcases e59 G with r9_11|b9_11
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 345903608865 0 1 3 2 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 53430589989120 2 3 11 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9))
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 207927923745 0 1 9 2 3 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 132149320876065 0 1 9 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e23 G with r2_7|b2_7
                          · rcases e21 G with r2_5|b2_5
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 232087114785 0 1 9 2 3 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 225643398945 0 1 9 8 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 92566904635425 0 1 9 10 11 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast10 6960112179745 0 1 4 8 9 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 11504225431585 0 1 3 5 4 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 185819482776865 0 1 4 5 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185819482773025 0 1 4 5 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 183987813455905 0 1 4 5 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 184271281280545 0 1 4 5 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 207927923745 0 1 9 2 3 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e53 G with r7_9|b7_9
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 132149320876065 0 1 9 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                  · exact Or.inr (fast10 6620813957665 0 1 4 5 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 186334476193825 0 1 4 5 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e53 G with r7_9|b7_9
            · rcases e23 G with r2_7|b2_7
              · rcases e44 G with r5_8|b5_8
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 53430589989120 2 3 11 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 158563873071360 2 3 9 4 5 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_2 G r2_11))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e7 G with r0_9|b0_9
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 619958449185 0 1 3 2 7 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_0 G r0_9))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 443195937825 0 1 7 2 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                              · rcases e45 G with r5_9|b5_9
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 149053424074785 0 1 7 6 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                    · rcases e54 G with r7_10|b7_10
                                      · rcases e31 G with r3_7|b3_7
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 619958453025 0 1 2 3 7 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_0 G r0_9))
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 413249590305 0 1 7 2 3 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 653731955745 0 1 7 2 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e37 G with r4_7|b4_7
                                                · rcases e5 G with r0_7|b0_7
                                                  · rcases e58 G with r9_10|b9_10
                                                    · rcases e13 G with r1_5|b1_5
                                                      · exact Or.inl (fast9 620173231905 0 1 5 4 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                      · rcases e21 G with r2_5|b2_5
                                                        · exact Or.inl (fast9 653763413025 0 1 7 2 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                                        · rcases e57 G with r8_11|b8_11
                                                          · exact Or.inl (fast9 132586451238945 0 1 7 4 5 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                                          · rcases e52 G with r7_8|b7_8
                                                            · rcases e47 G with r5_11|b5_11
                                                              · exact Or.inl (fast9 132560749658145 0 1 7 6 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                                              · rcases e32 G with r3_8|b3_8
                                                                · exact Or.inl (fast9 645058286625 0 1 7 2 3 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_0 G r0_9))
                                                                · exact Or.inr (fast10 111080911374625 0 1 4 5 10 11 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_0 G b0_6))
                                                            · exact Or.inr (fast10 129779320767265 0 1 2 3 5 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                                    · rcases e52 G with r7_8|b7_8
                                                      · rcases e24 G with r2_8|b2_8
                                                        · exact Or.inl (fast9 645058282785 0 1 7 3 2 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_0 G r0_9))
                                                        · exact Or.inr (fast10 130103159456545 0 1 2 8 9 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                                                      · exact Or.inr (fast10 7115054793505 0 1 2 3 5 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                                  · exact Or.inr (fast10 129745211840545 0 1 4 5 3 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 94560591561505 0 1 2 3 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 111053262522145 0 1 4 5 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 131943983437345 0 1 4 5 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 184271281280545 0 1 4 5 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 95137830679585 0 1 3 2 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 132667249219105 0 1 4 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 185818310604865 0 6 7 1 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e21 G with r2_5|b2_5
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 654819271440 1 3 2 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 74320774037760 2 7 10 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9))
                              · exact Or.inr (fast10 9241062756385 0 1 4 5 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 95137825004065 0 1 4 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 186332865586465 0 1 4 5 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 7733529237025 0 1 4 5 3 2 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                · rcases e33 G with r3_9|b3_9
                  · rcases e59 G with r9_11|b9_11
                    · rcases e22 G with r2_6|b2_6
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 129950834499840 2 3 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 130293088723200 2 3 7 5 4 10 11 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_2 G r2_6))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 207896466465 0 1 9 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 92566904643840 2 3 9 10 11 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 158910405484800 2 3 7 5 4 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_2 G r2_11))
                                  · exact Or.inr (fast10 184052237961505 0 1 4 5 8 9 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 6621132719905 0 1 4 5 8 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e54 G with r7_10|b7_10
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 53430589989120 2 3 11 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9))
                            · exact Or.inr (fast10 129764019112225 0 1 4 5 8 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 185819734431265 0 1 4 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 6621384374305 0 1 4 5 8 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 184271281280545 0 1 4 5 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 186251261212705 0 1 4 5 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 185818310726785 0 6 7 2 3 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 7179478454305 0 1 4 5 3 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))

theorem b910_552 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (b1_11 : G.blue 1 11) (r4_9 : G.red 4 9) (r5_7 : G.red 5 7) (r6_9 : G.red 6 9) (b0_10 : G.blue 0 10) (b0_3 : G.blue 0 3) (r2_9 : G.red 2 9) (b3_10 : G.blue 3 10) (b6_8 : G.blue 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e23 G with r2_7|b2_7
    · rcases e18 G with r1_10|b1_10
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 150909856588560 1 3 2 9 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_1 G r1_10))
        · rcases e35 G with r3_11|b3_11
          · exact Or.inl (fast9 150771878557200 1 9 4 5 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 74149667538465 0 1 10 11 7 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) r2_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
            · rcases e37 G with r4_7|b4_7
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 74257149591585 0 1 10 11 7 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e20 G with r2_4|b2_4
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 74321456727585 0 1 10 11 7 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 74081894729505 0 1 10 11 4 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 150995850166800 1 2 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 150771880903440 1 9 2 3 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10))
                            · exact Or.inr (fast10 132668083684705 0 6 7 3 2 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 150785296196880 1 9 8 4 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_1 G r1_10))
                        · exact Or.inr (fast10 148461008269345 0 1 3 7 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 150785402077200 1 9 8 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                      · exact Or.inr (fast10 57217714181665 0 1 11 10 3 2 4 5 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_6 b6_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 113286895064065 0 5 4 2 3 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 75894348132385 0 1 3 11 10 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
      · rcases e37 G with r4_7|b4_7
        · rcases e9 G with r0_11|b0_11
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 167333275763745 0 1 9 2 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 158675427013665 0 1 3 2 9 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_0 G r0_11))
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 167333541971745 0 1 9 4 5 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e15 G with r1_7|b1_7
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 158764271699745 0 1 7 4 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 167495940375585 0 1 7 2 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 158555284242465 0 1 9 8 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 167607714250785 0 1 7 5 4 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 57544097700385 0 1 11 10 9 8 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 158537988068385 0 1 9 2 3 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_7 r7_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 6619424922145 0 1 7 6 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · rcases e42 G with r5_6|b5_6
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 653999416080 1 3 2 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 53430557548800 2 3 11 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                · rcases e5 G with r0_7|b0_7
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 208683881505 0 1 9 2 3 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 234353021985 0 1 9 2 3 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 148642716844065 0 1 9 6 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e45 G with r5_9|b5_9
                          · rcases e21 G with r2_5|b2_5
                            · rcases e59 G with r9_11|b9_11
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 148642649605665 0 1 9 4 5 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 148642750267425 0 1 9 4 5 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 496476882465 0 1 8 4 5 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) r2_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e53 G with r7_9|b7_9
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 208648111905 0 1 9 6 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_0 G r0_7))
                                        · exact Or.inr (fast10 185831767171105 0 1 8 6 7 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186106670774305 0 1 8 9 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 59669989530145 0 1 11 9 8 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 509276915745 0 1 6 5 4 8 9 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_0 G r0_7))
                              · exact Or.inr (fast10 185834703181345 0 1 6 8 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186251331776545 0 1 3 6 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e41 G with r4_11|b4_11
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 132574371651840 2 3 8 4 5 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 132561537081600 2 3 6 4 5 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 92566872195105 0 1 9 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e21 G with r2_5|b2_5
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 130105450103040 2 5 4 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                                  · exact Or.inr (fast10 57196190271265 0 1 11 10 8 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 57196190267425 0 1 11 10 8 6 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 74185516797985 0 1 10 11 3 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 113286897283105 0 1 3 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 95076231426625 0 2 3 1 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
            · rcases e58 G with r9_10|b9_10
              · rcases e28 G with r3_4|b3_4
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 208433206305 0 1 9 2 3 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 57520727466240 2 3 11 10 9 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7))
                      · rcases e12 G with r1_4|b1_4
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 581582406945 0 1 4 3 2 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 590138787105 0 1 4 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 167608250999040 2 3 4 5 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                              · rcases e53 G with r7_9|b7_9
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 132561481450785 0 1 4 3 2 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 74393270117665 0 1 10 11 2 3 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 b5_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 3661048617505 0 1 10 8 9 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 148459927869985 0 1 4 5 6 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57197815962145 0 1 11 10 8 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 57196188047905 0 1 11 10 8 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 57544097700385 0 1 11 10 9 8 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 3317418138145 0 1 10 8 6 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · rcases e2 G with r0_4|b0_4
      · rcases e58 G with r9_10|b9_10
        · rcases e12 G with r1_4|b1_4
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 345586086945 0 1 3 2 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
            · rcases e7 G with r0_9|b0_9
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 106172938156065 0 1 4 5 7 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 130105306447905 0 1 4 8 9 10 11 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_0 G r0_5))
                  · exact Or.inr (fast10 57198069717025 0 1 11 10 8 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_0 G b0_5))
              · exact Or.inr (fast10 57902467405345 0 1 11 10 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 11035788662305 0 1 4 5 3 2 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_8 b8_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 57546236799265 0 1 11 10 9 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
      · rcases e47 G with r5_11|b5_11
        · rcases e58 G with r9_10|b9_10
          · rcases e12 G with r1_4|b1_4
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 113800951037985 0 1 4 5 7 11 10 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_0 G r0_6))
              · rcases e33 G with r3_9|b3_9
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 95177552332560 1 4 5 7 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_1 G r1_9))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 70988665620240 1 4 5 11 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_1 G r1_9))
                    · exact Or.inr (fast10 57196190271265 0 1 11 10 8 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 57619536435745 0 1 11 10 3 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
            · exact Or.inr (fast10 11035788662305 0 1 4 5 3 2 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_8 b8_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 57546236799265 0 1 11 10 9 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 148461007282945 0 3 2 7 6 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
  · rcases e5 G with r0_7|b0_7
    · rcases e50 G with r6_10|b6_10
      · rcases e59 G with r9_11|b9_11
        · exact Or.inl (fast9 76074986176545 0 1 9 11 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
        · rcases e13 G with r1_5|b1_5
          · exact Or.inl (fast9 148780187123745 0 1 5 4 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
          · exact Or.inr (fast10 132375190477345 0 1 5 4 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 57200467221025 0 1 11 10 6 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 57211806502945 0 1 11 10 3 5 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))

theorem b910_553 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (b1_11 : G.blue 1 11) (r4_9 : G.red 4 9) (r5_7 : G.red 5 7) (r6_9 : G.red 6 9) (b0_10 : G.blue 0 10) (b0_3 : G.blue 0 3) (b2_9 : G.blue 2 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e20 G with r2_4|b2_4
    · rcases e48 G with r6_8|b6_8
      · rcases e18 G with r1_10|b1_10
        · exact Or.inl (fast9 74248543076385 0 1 10 11 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
        · rcases e41 G with r4_11|b4_11
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 654568596240 1 3 2 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 148641644347425 0 1 9 6 7 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 105778426478625 0 1 9 8 6 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 225033418785 0 1 9 8 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
                  · exact Or.inr (fast10 113903690332705 0 1 3 7 6 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
          · exact Or.inr (fast10 64360090461985 0 1 11 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
      · rcases e54 G with r7_10|b7_10
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 94783226314785 0 1 9 8 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
          · rcases e40 G with r4_10|b4_10
            · rcases e15 G with r1_7|b1_7
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 370240223265 0 1 7 6 9 8 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_0 G r0_4))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 132148969930785 0 1 9 6 7 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e5 G with r0_7|b0_7
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 148659824362785 0 1 9 8 2 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 131943861871905 0 1 6 4 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 148436536288545 0 1 6 4 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 148732889137185 0 1 6 9 8 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                · exact Or.inr (fast10 64278485112865 0 1 11 5 4 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 169685626680865 0 1 6 8 9 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 53294793774625 0 1 11 5 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 52812650486305 0 1 11 5 4 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 169623123141505 0 3 2 9 8 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 64132460672545 0 1 11 8 9 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 57755868113185 0 1 11 10 7 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
    · exact Or.inr (fast10 57608406345505 0 1 11 10 8 9 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
  · exact Or.inr (fast10 57608406468385 0 1 11 10 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))

theorem b910_554 (b0_2 : G.blue 0 2) (_r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (b1_11 : G.blue 1 11) (r4_9 : G.red 4 9) (r5_7 : G.red 5 7) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e31 G with r3_7|b3_7
  · rcases e42 G with r5_6|b5_6
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 150841236652065 0 1 9 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e38 G with r4_8|b4_8
        · rcases e10 G with r1_2|b1_2
          · exact Or.inl (fast9 653999419920 1 2 3 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
          · rcases e5 G with r0_7|b0_7
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 208680552225 0 1 9 4 5 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
              · rcases e41 G with r4_11|b4_11
                · rcases e12 G with r1_4|b1_4
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 654247618320 1 4 5 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 94766716157985 0 1 9 4 11 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 88186826391585 0 1 9 8 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 130105448005665 0 1 4 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e37 G with r4_7|b4_7
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 363075958305 0 1 4 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 129968009183265 0 1 9 8 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 64132460672545 0 1 11 8 9 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 11615610487585 0 1 2 3 5 4 7 6 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 b9_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 130395380138785 0 1 2 3 5 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                  · exact Or.inr (fast10 11583648650785 0 1 4 5 3 2 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · rcases e6 G with r0_8|b0_8
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74257038508065 0 1 10 11 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 246431634465 0 1 9 2 3 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 64360090461985 0 1 11 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 148803515122465 0 1 2 6 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 53438122845985 0 1 11 4 5 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e40 G with r4_10|b4_10
              · rcases e47 G with r5_11|b5_11
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 225609879585 0 1 9 8 4 5 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                  · exact Or.inr (fast10 95140655932225 0 3 2 1 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 95140660130305 0 2 3 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 7179730235905 0 2 3 5 4 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
        · rcases e5 G with r0_7|b0_7
          · rcases e51 G with r6_11|b6_11
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 132150075850785 0 1 9 4 5 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
              · exact Or.inr (fast10 11504477090305 0 2 3 5 4 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 53146001316385 0 1 11 6 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · rcases e26 G with r2_10|b2_10
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 92979070509840 1 3 2 10 11 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_1 G r1_9))
              · exact Or.inr (fast10 95140655936065 0 2 3 1 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 11292063992065 0 7 6 9 8 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_0 G b0_10))
    · exact Or.inr (fast10 57608522209825 0 1 11 10 8 9 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 57610661304865 0 1 11 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))

theorem b910_555 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) (b1_11 : G.blue 1 11) (r4_9 : G.red 4 9) (b5_7 : G.blue 5 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e48 G with r6_8|b6_8
  · rcases e25 G with r2_9|b2_9
    · rcases e40 G with r4_10|b4_10
      · rcases e53 G with r7_9|b7_9
        · rcases e1 G with r0_3|b0_3
          · rcases e13 G with r1_5|b1_5
            · exact Or.inl (fast9 482734282785 0 1 5 4 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 207323830305 0 1 9 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 132149248561185 0 1 9 4 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                · rcases e49 G with r6_9|b6_9
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 113457275338785 0 1 9 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 132166428721185 0 1 9 8 6 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 3781266020385 0 1 10 4 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 111256950577185 0 1 9 4 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 113882467672320 2 3 8 6 7 11 10 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_2 G r2_9))
                              · exact Or.inr (fast10 113285218212385 0 1 5 7 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 57176879683105 0 1 11 10 3 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 9239635466785 0 1 5 7 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 93013540020480 2 3 4 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
            · rcases e45 G with r5_9|b5_9
              · rcases e52 G with r7_8|b7_8
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150841235669025 0 1 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 158774259351585 0 1 6 4 5 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_0 G r0_11))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 95108889772065 0 1 6 7 11 10 4 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 74287206048000 2 3 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 95176517698320 1 6 2 3 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_1 G r1_9))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 132303834120225 0 1 6 8 9 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                  · rcases e32 G with r3_8|b3_8
                                    · exact Or.inl (fast9 113882467672320 2 3 8 6 7 11 10 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_2 G r2_9))
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 129950833508385 0 1 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 57198672044065 0 1 11 10 8 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 57176910879265 0 1 11 10 3 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                          · exact Or.inr (fast10 57610670743585 0 1 11 10 8 9 6 7 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_0 G b0_3))
                    · exact Or.inr (fast10 169326524248705 0 2 3 4 5 7 6 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_1 G b1_6) b1_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 57197697997345 0 1 11 10 8 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 57608404245025 0 1 11 10 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 57610283817505 0 1 11 10 8 9 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · rcases e30 G with r3_6|b3_6
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 150841231168545 0 1 9 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e4 G with r0_6|b0_6
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 129950834491425 0 1 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · rcases e32 G with r3_8|b3_8
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 150793986523920 1 9 2 3 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 240674698785 0 1 9 4 5 2 3 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_0 G r0_6))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 76106971510305 0 1 9 11 10 2 3 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_0 G r0_6))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 208148124705 0 1 9 2 3 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                            · rcases e13 G with r1_5|b1_5
                              · exact Or.inl (fast9 106070008922145 0 1 5 4 7 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 234227192865 0 1 9 2 3 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_4 G r4_8) r4_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 225368888865 0 1 9 8 3 2 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_4 G r4_7) r4_6 (r6_0 G r0_6))
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e58 G with r9_10|b9_10
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 111340467790080 2 3 8 9 10 11 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) r4_6 (r6_2 G r2_6))
                                        · exact Or.inr (fast10 57198385695265 0 1 11 10 8 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 57543980718625 0 1 11 10 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 11585258013985 0 1 5 3 2 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e52 G with r7_8|b7_8
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 129950829007905 0 1 9 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 105777955602465 0 1 9 8 7 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 131964631794465 0 1 2 3 8 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                      · rcases e53 G with r7_9|b7_9
                                        · rcases e14 G with r1_6|b1_6
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 498276521505 0 1 6 8 3 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                            · rcases e13 G with r1_5|b1_5
                                              · exact Or.inl (fast9 378111555105 0 1 5 4 9 2 3 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_0 G r0_6))
                                              · rcases e1 G with r0_3|b0_3
                                                · exact Or.inl (fast9 92841674053665 0 1 6 10 11 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                                · rcases e51 G with r6_11|b6_11
                                                  · rcases e22 G with r2_6|b2_6
                                                    · rcases e9 G with r0_11|b0_11
                                                      · exact Or.inl (fast9 158838678377505 0 1 6 2 3 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
                                                      · rcases e42 G with r5_6|b5_6
                                                        · rcases e2 G with r0_4|b0_4
                                                          · exact Or.inl (fast9 572355340065 0 1 6 7 8 3 2 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_0 G r0_4))
                                                          · rcases e45 G with r5_9|b5_9
                                                            · rcases e20 G with r2_4|b2_4
                                                              · exact Or.inl (fast9 238521967905 0 1 9 4 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                                              · rcases e33 G with r3_9|b3_9
                                                                · rcases e7 G with r0_9|b0_9
                                                                  · rcases e12 G with r1_4|b1_4
                                                                    · exact Or.inl (fast9 652923336225 0 1 4 5 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                                                    · rcases e27 G with r2_11|b2_11
                                                                      · exact Or.inl (fast9 106207880693025 0 1 6 3 2 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                                                      · rcases e58 G with r9_10|b9_10
                                                                        · rcases e11 G with r1_3|b1_3
                                                                          · exact Or.inl (fast9 132561565135905 0 1 3 2 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                                                          · rcases e23 G with r2_7|b2_7
                                                                            · exact Or.inl (fast9 132561531585825 0 1 6 3 2 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                                                            · rcases e44 G with r5_8|b5_8
                                                                              · exact Or.inl (fast9 644303311905 0 1 6 2 3 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_0 G r0_9))
                                                                              · exact Or.inr (fast10 185853174756385 0 1 3 2 7 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                                                        · rcases e38 G with r4_8|b4_8
                                                                          · exact Or.inl (fast9 644304294945 0 1 6 2 3 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                                                                          · exact Or.inr (fast10 186397291332385 0 1 2 3 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                                                  · exact Or.inr (fast10 62298505180705 0 1 11 5 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                                · exact Or.inr (fast10 183987819004705 0 1 2 3 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_0 G b0_11))
                                                            · exact Or.inr (fast10 95137830675265 0 3 2 1 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                                        · exact Or.inr (fast10 185819450589985 0 1 2 3 5 6 7 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_6 (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 150634510066465 0 1 2 6 7 4 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                                                  · exact Or.inr (fast10 169326809596705 0 1 2 3 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 131942526065185 0 1 6 7 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 11585411498785 0 1 2 3 5 4 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 61574383770145 0 1 11 5 4 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 57197698980385 0 1 11 10 8 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 3661301811745 0 1 10 8 9 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                    · exact Or.inr (fast10 59669989530145 0 1 11 9 8 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · rcases e52 G with r7_8|b7_8
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 105777955602465 0 1 9 8 7 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 76279575512865 0 1 7 11 10 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_0 G r0_6))
                        · exact Or.inr (fast10 59889028536865 0 1 11 5 4 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e58 G with r9_10|b9_10
                          · rcases e42 G with r5_6|b5_6
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 105777956585505 0 1 9 8 7 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_0 G r0_6))
                              · exact Or.inr (fast10 113284867267105 0 1 7 5 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 7731819223585 0 1 7 6 5 4 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 7113275709985 0 1 7 5 4 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 11365364887585 0 1 7 6 9 8 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 57210850089505 0 1 11 10 4 5 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e11 G with r1_3|b1_3
              · rcases e24 G with r2_8|b2_8
                · rcases e53 G with r7_9|b7_9
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 95177607225360 1 3 6 7 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_1 G r1_9))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 345335411745 0 1 3 2 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158902884774945 0 1 3 2 8 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 151133003719440 1 3 2 8 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_1 G r1_10))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 581264028705 0 1 3 2 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                · rcases e13 G with r1_5|b1_5
                                  · exact Or.inl (fast9 507973739280 1 3 2 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5))
                                  · rcases e37 G with r4_7|b4_7
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 141357129016080 1 3 2 7 6 4 5 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_1 G r1_9))
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 74321574109440 2 3 10 11 7 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9))
                                        · rcases e45 G with r5_9|b5_9
                                          · exact Or.inl (fast9 637358514960 1 3 2 8 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_1 G r1_9))
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 105915907384080 1 3 2 8 9 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_1 G r1_4))
                                            · exact Or.inr (fast10 92361569284705 0 2 3 10 11 1 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 92979180610320 1 3 2 10 11 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_1 G r1_9))
                                      · exact Or.inr (fast10 57177196225825 0 1 11 10 2 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 57177194985505 0 1 11 10 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 59669989530145 0 1 11 9 8 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 57610283817505 0 1 11 10 8 9 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 57198671590945 0 1 11 10 8 2 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 94560592540225 0 2 3 1 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 57176624568865 0 1 11 10 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
    · rcases e5 G with r0_7|b0_7
      · rcases e40 G with r4_10|b4_10
        · exact Or.inl (fast9 148659908247585 0 1 9 8 6 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
        · rcases e32 G with r3_8|b3_8
          · rcases e30 G with r3_6|b3_6
            · rcases e14 G with r1_6|b1_6
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 148453715891745 0 1 6 8 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e2 G with r0_4|b0_4
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 208714102305 0 1 9 4 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 141100739592225 0 1 6 8 9 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 113264000835585 0 3 8 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 123353155541025 0 1 9 4 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 132149248561185 0 1 9 4 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                              · rcases e37 G with r4_7|b4_7
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 371833731105 0 1 6 4 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_0 G r0_7))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 148870327713825 0 1 6 3 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 225862766625 0 1 9 8 3 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_5 G r5_6) (r5_4 G) r4_7 (r7_0 G r0_7))
                                        · rcases e6 G with r0_8|b0_8
                                          · rcases e53 G with r7_9|b7_9
                                            · rcases e13 G with r1_5|b1_5
                                              · exact Or.inl (fast9 582323822625 0 1 5 4 6 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                              · rcases e20 G with r2_4|b2_4
                                                · exact Or.inl (fast9 590340310305 0 1 6 3 2 4 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 r4_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                                · rcases e10 G with r1_2|b1_2
                                                  · exact Or.inl (fast9 590373864225 0 1 2 3 6 4 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                                  · rcases e49 G with r6_9|b6_9
                                                    · rcases e52 G with r7_8|b7_8
                                                      · rcases e18 G with r1_10|b1_10
                                                        · exact Or.inl (fast9 74257149591585 0 1 10 11 7 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                                        · rcases e44 G with r5_8|b5_8
                                                          · exact Or.inl (fast9 379088965665 0 1 6 7 9 4 5 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_0 G r0_3))
                                                          · exact Or.inr (fast10 57546529311265 0 1 11 10 9 8 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                                      · exact Or.inr (fast10 9304311634465 0 1 5 6 7 8 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 6006917827105 0 1 5 4 10 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 57795351480865 0 1 11 10 4 5 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 62234082890785 0 1 11 2 3 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 59376220460065 0 1 11 2 3 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 148659924652065 0 1 9 8 3 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 61574383770145 0 1 11 5 4 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 59953453050145 0 1 11 5 4 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 57608406468385 0 1 11 10 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 8350546135585 0 1 6 7 5 4 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
            · exact Or.inr (fast10 57176624568865 0 1 11 10 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 57827446323745 0 1 11 10 4 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
      · exact Or.inr (fast10 57611090167585 0 1 11 10 8 9 2 3 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_7 (b7_0 G b0_7))
  · exact Or.inr (fast10 57198067620385 0 1 11 10 8 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_556 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (r0_7 : G.red 0 7) (r4_8 : G.red 4 8) (r5_9 : G.red 5 9) (r1_6 : G.red 1 6) (r1_11 : G.red 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · exact Or.inl (fast9 151046002573425 0 7 6 4 5 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
  · rcases e58 G with r9_10|b9_10
    · exact Or.inl (fast9 57520758915105 0 1 11 10 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
    · rcases e22 G with r2_6|b2_6
      · rcases e34 G with r3_10|b3_10
        · exact Or.inl (fast9 167263293699600 1 9 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
        · rcases e32 G with r3_8|b3_8
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 167147283563280 1 6 2 3 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 225872205345 0 1 9 8 3 2 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) r4_7 (r7_0 G r0_7))
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 644304294945 0 1 6 2 3 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 132668859953665 0 2 3 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e42 G with r5_6|b5_6
            · rcases e37 G with r4_7|b4_7
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 57177129092385 0 1 11 10 2 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_5 G r5_6) (r5_4 G) r4_7 (r7_0 G r0_7))
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 52779082597665 0 1 11 3 2 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_7 (r7_0 G r0_7))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 57619407962145 0 1 11 10 5 9 8 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_0 G r0_7))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 207891044385 0 1 9 5 4 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 167415448469520 1 6 8 9 5 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 414790997025 0 1 6 2 3 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_0 G r0_7))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 15407023905 0 1 8 4 5 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 57690091487265 0 1 11 10 6 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 53221495406625 0 1 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 290033567265 0 1 8 9 5 2 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 146524800098560 2 3 8 9 10 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 436282589985 0 1 2 6 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_0 G r0_7))
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 53277331095585 0 1 11 8 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 132310772630305 0 1 2 3 9 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 9239642386945 0 2 3 7 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 53221495406625 0 1 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 146522816092705 0 1 8 9 10 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 53212907569185 0 1 11 4 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 99610612998400 2 3 5 4 11 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_2 G b2_10))
              · rcases e16 G with r1_8|b1_8
                · rcases e7 G with r0_9|b0_9
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 57793189446945 0 1 11 10 2 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 53395142952225 0 1 11 3 2 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                      · rcases e13 G with r1_5|b1_5
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 57794531622945 0 1 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 296473761825 0 1 5 9 8 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 652905768225 0 1 5 6 2 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_2 G r2_6) (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 442441946145 0 1 6 2 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 123508631994465 0 5 4 8 9 1 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 363329685345 0 5 4 8 9 1 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9) r1_2 r2_6 (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 169326809596705 0 1 2 3 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 130105307902465 0 2 3 8 9 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 113285403023905 0 1 5 4 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 132668859953665 0 2 3 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 92373481134625 0 1 8 10 11 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · rcases e20 G with r2_4|b2_4
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 290318583585 0 1 8 9 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) (r7_0 G r0_7))
                · exact Or.inr (fast10 92373598116385 0 1 8 10 11 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 111340460581120 2 3 8 9 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
      · rcases e44 G with r5_8|b5_8
        · rcases e40 G with r4_10|b4_10
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 94597250744385 0 7 6 1 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 57202932252705 0 1 11 10 4 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_5 G r5_8) r5_6 (r6_7 G) (r7_0 G r0_7))
              · exact Or.inr (fast10 132604519002625 0 2 3 5 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
          · rcases e11 G with r1_3|b1_3
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 53075467763745 0 1 11 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
              · exact Or.inr (fast10 146744439742720 2 3 5 4 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
            · exact Or.inr (fast10 129744675093025 0 1 3 5 4 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
        · rcases e28 G with r3_4|b3_4
          · rcases e7 G with r0_9|b0_9
            · rcases e16 G with r1_8|b1_8
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 619608237345 0 1 6 7 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 57794531622945 0 1 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 57793088808225 0 1 11 10 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 483593110305 0 1 2 3 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 290318610465 0 1 8 9 5 4 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 70878102749265 0 5 4 11 1 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_1 G r1_11) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 169325956195105 0 1 2 7 6 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 8286696915745 0 1 2 3 6 7 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                    · exact Or.inr (fast10 169760851505665 0 2 3 5 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169339944719905 0 1 8 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169477383673345 0 9 8 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 148870449537280 2 3 4 5 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))

theorem b910_557 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (r0_7 : G.red 0 7) (r4_8 : G.red 4 8) (r5_9 : G.red 5 9) (r1_6 : G.red 1 6) (b1_11 : G.blue 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e33 G with r3_9|b3_9
  · rcases e23 G with r2_7|b2_7
    · exact Or.inl (fast9 414788646945 0 1 6 4 5 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_0 G r0_7))
    · rcases e40 G with r4_10|b4_10
      · rcases e9 G with r0_11|b0_11
        · exact Or.inl (fast9 167469958758465 0 7 6 1 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 129951085166625 0 1 9 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
          · rcases e37 G with r4_7|b4_7
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 414790997025 0 1 6 2 3 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_0 G r0_7))
              · rcases e7 G with r0_9|b0_9
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 111669200324385 0 1 6 4 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 619606017825 0 1 6 7 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 130361971802145 0 1 6 7 4 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_0 G r0_9))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 7216669493025 0 1 6 7 4 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 645369530145 0 1 6 7 4 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 130361980157985 0 1 6 7 4 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 371841318945 0 1 6 3 9 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_0 G r0_7))
                                    · rcases e53 G with r7_9|b7_9
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 111632961503265 0 1 6 4 10 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 130307433234465 0 1 8 5 4 10 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_0 G r0_7))
                                          · rcases e18 G with r1_10|b1_10
                                            · exact Or.inl (fast9 6150988103745 0 7 6 1 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                            · exact Or.inr (fast10 109214441708065 0 1 10 8 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 57610409646625 0 1 11 10 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 92868333207585 0 1 4 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 496471663905 0 1 8 4 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                          · rcases e53 G with r7_9|b7_9
                                            · rcases e59 G with r9_11|b9_11
                                              · exact Or.inl (fast9 111547146043425 0 1 8 4 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                              · rcases e15 G with r1_7|b1_7
                                                · rcases e10 G with r1_2|b1_2
                                                  · exact Or.inl (fast9 346154287905 0 1 2 3 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                                  · rcases e4 G with r0_6|b0_6
                                                    · rcases e18 G with r1_10|b1_10
                                                      · rcases e41 G with r4_11|b4_11
                                                        · exact Or.inl (fast9 74150872154145 0 1 10 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                                        · rcases e34 G with r3_10|b3_10
                                                          · exact Or.inl (fast9 6887383191585 0 1 8 9 3 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                                                          · rcases e8 G with r0_10|b0_10
                                                            · exact Or.inl (fast9 10330243072065 0 6 7 1 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                                                            · exact Or.inr (fast10 134728834761505 0 1 2 3 5 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                                                      · rcases e1 G with r0_3|b0_3
                                                        · rcases e30 G with r3_6|b3_6
                                                          · exact Or.inl (fast9 427757432865 0 1 8 4 5 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_3 G r3_9) r3_6 (r6_7 G) (r7_0 G r0_7))
                                                          · exact Or.inr (fast10 109214441708065 0 1 10 8 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                                        · exact Or.inr (fast10 109212436310305 0 1 10 8 9 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                                    · exact Or.inr (fast10 141246883447585 0 1 2 3 5 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 176575575254305 0 1 7 6 2 3 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                            · exact Or.inr (fast10 53220357478945 0 1 11 6 7 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 53220105820705 0 1 11 7 6 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 129766401444385 0 1 4 5 8 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                            · exact Or.inr (fast10 57608405228065 0 1 11 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e3 G with r0_5|b0_5
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 111630555021345 0 1 6 4 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 433851758625 0 1 6 4 8 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_0 G r0_5))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 345872155425 0 1 2 3 9 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 130361980157985 0 1 6 7 4 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 645369530145 0 1 6 7 4 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                      · rcases e41 G with r4_11|b4_11
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 95176525907745 0 1 6 4 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                                          · rcases e58 G with r9_10|b9_10
                                            · exact Or.inl (fast9 113800587313185 0 1 6 7 4 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_0 G r0_5))
                                            · rcases e30 G with r3_6|b3_6
                                              · exact Or.inl (fast9 371842301985 0 1 6 3 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                                              · exact Or.inr (fast10 181709731558945 0 1 8 9 10 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                        · rcases e53 G with r7_9|b7_9
                                          · rcases e49 G with r6_9|b6_9
                                            · rcases e59 G with r9_11|b9_11
                                              · exact Or.inl (fast9 130293261729825 0 1 6 7 4 10 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_0 G r0_5))
                                              · rcases e48 G with r6_8|b6_8
                                                · rcases e20 G with r2_4|b2_4
                                                  · exact Or.inl (fast9 550889682465 0 1 6 7 4 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                                  · rcases e54 G with r7_10|b7_10
                                                    · exact Or.inl (fast9 6078512627745 0 1 6 7 10 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_4 G r4_10) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                                    · exact Or.inr (fast10 97201991983360 2 3 5 4 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                                                · exact Or.inr (fast10 175936163640865 0 1 8 6 7 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                                            · exact Or.inr (fast10 176209716147745 0 1 8 9 6 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                                          · exact Or.inr (fast10 176210974438945 0 1 8 9 7 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 92371972425505 0 1 8 10 11 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 92373849774625 0 1 8 10 11 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 92373851871265 0 1 8 10 11 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_0 G b0_5))
                      · exact Or.inr (fast10 176209780897825 0 1 8 9 4 5 3 2 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_11 (b11_0 G b0_11))
                · rcases e3 G with r0_5|b0_5
                  · rcases e44 G with r5_8|b5_8
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 298909642785 0 1 3 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 132668939318305 0 1 3 2 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 53503825311265 0 1 11 6 7 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 132668941415425 0 5 3 2 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · rcases e6 G with r0_8|b0_8
              · rcases e25 G with r2_9|b2_9
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 414788650785 0 1 6 4 5 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 7922475466785 0 1 9 8 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 57176308029985 0 1 11 10 6 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57198233754145 0 1 11 10 8 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 132668691063040 2 3 5 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
              · exact Or.inr (fast10 150677775266305 0 2 3 5 4 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
      · rcases e30 G with r3_6|b3_6
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 427757432865 0 1 8 4 5 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_3 G r3_9) r3_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e59 G with r9_11|b9_11
            · rcases e42 G with r5_6|b5_6
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 151139953999905 0 1 6 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e22 G with r2_6|b2_6
                  · rcases e53 G with r7_9|b7_9
                    · rcases e2 G with r0_4|b0_4
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 552263369505 0 1 2 3 6 4 5 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_0 G r0_7))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 582292472865 0 1 6 2 5 4 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 74011011278625 0 1 10 11 9 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 113593354371105 0 1 6 3 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_9 r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 414790997025 0 1 6 2 3 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_0 G r0_7))
                                · exact Or.inr (fast10 92373481134625 0 1 8 10 11 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 92373482374945 0 1 8 10 11 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 11284230272545 0 1 8 9 7 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 63772841047585 0 1 11 7 6 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 92373598116385 0 1 8 10 11 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 94845771684385 0 1 8 9 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 57177161431585 0 1 11 10 4 5 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
  · rcases e20 G with r2_4|b2_4
    · rcases e50 G with r6_10|b6_10
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 414872511345 0 3 2 4 5 9 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_1 G r1_9) r1_6 (r6_7 G) (r7_0 G r0_7))
        · rcases e42 G with r5_6|b5_6
          · rcases e35 G with r3_11|b3_11
            · exact Or.inl (fast9 74285796775440 1 6 10 11 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_1 G r1_9))
            · rcases e37 G with r4_7|b4_7
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167333658427425 0 1 9 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 94783872172065 0 1 9 8 11 10 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_7 (r7_0 G r0_7))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 225763087905 0 1 9 8 3 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 92773767708705 0 1 6 10 11 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_0 G r0_7))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 509230789665 0 1 3 2 4 8 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_0 G r0_7))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 436265813025 0 1 6 2 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_0 G r0_7))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 6599544886305 0 1 6 2 3 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_0 G r0_7))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 94560475087905 0 1 6 2 11 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 (r7_0 G r0_7))
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 225846953505 0 1 9 8 6 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) r2_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 3734884319265 0 1 10 4 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 74248542525985 0 1 10 11 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 130041023314465 0 1 3 9 8 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                          · exact Or.inr (fast10 59669989530145 0 1 11 9 8 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 208713119265 0 1 9 5 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 3734817472545 0 1 10 6 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_0 G r0_7))
                          · exact Or.inr (fast10 57198067620385 0 1 11 10 8 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 113458410749985 0 1 9 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 73669298985505 0 1 10 11 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · rcases e13 G with r1_5|b1_5
                · rcases e48 G with r6_8|b6_8
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 298772236065 0 1 5 9 8 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_0 G r0_7))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 298906421025 0 1 5 9 8 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) r2_6 (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 57610694851105 0 1 11 10 8 9 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                  · exact Or.inr (fast10 57198069194785 0 1 11 10 8 6 7 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                · exact Or.inr (fast10 113903878316065 0 1 5 4 7 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
          · rcases e52 G with r7_8|b7_8
            · rcases e2 G with r0_4|b0_4
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 92395809472545 0 1 6 10 11 5 4 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_7 G r7_8) (r7_0 G r0_7))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 4915915456545 0 1 6 10 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                  · exact Or.inr (fast10 59953453046305 0 1 11 5 4 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 111276036071425 0 3 9 8 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 57197815962145 0 1 11 10 8 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 59954606152225 0 1 11 7 6 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 57608405350945 0 1 11 10 8 9 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))

theorem b910_558 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (r0_7 : G.red 0 7) (r4_8 : G.red 4 8) (r5_9 : G.red 5 9) (b1_6 : G.blue 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e33 G with r3_9|b3_9
  · rcases e40 G with r4_10|b4_10
    · rcases e44 G with r5_8|b5_8
      · rcases e10 G with r1_2|b1_2
        · exact Or.inl (fast9 346154287905 0 1 2 3 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 129951085166625 0 1 9 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
          · rcases e7 G with r0_9|b0_9
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 234478847265 0 1 9 3 2 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 94766713208865 0 1 9 5 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e3 G with r0_5|b0_5
                  · rcases e12 G with r1_4|b1_4
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 346151937825 0 1 4 5 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 436212037665 0 1 4 5 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_0 G r0_7))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57658197737505 0 1 11 10 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · rcases e39 G with r4_9|b4_9
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 92868333207585 0 1 4 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 92908742211105 0 1 4 10 11 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 483590890785 0 1 4 5 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 4881633207585 0 1 4 10 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                        · rcases e52 G with r7_8|b7_8
                                          · rcases e35 G with r3_11|b3_11
                                            · exact Or.inl (fast9 92842563428385 0 1 4 10 11 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                            · rcases e59 G with r9_11|b9_11
                                              · exact Or.inl (fast9 92812213420065 0 1 4 10 11 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                              · rcases e2 G with r0_4|b0_4
                                                · rcases e9 G with r0_11|b0_11
                                                  · exact Or.inl (fast9 167359105400865 0 1 9 6 7 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e37 G with r4_7|b4_7
                                                    · rcases e20 G with r2_4|b2_4
                                                      · exact Or.inl (fast9 453236708385 0 1 4 2 3 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                                      · rcases e34 G with r3_10|b3_10
                                                        · rcases e30 G with r3_6|b3_6
                                                          · exact Or.inl (fast9 641682604065 0 1 4 5 8 7 6 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_9 (r9_0 G r0_9))
                                                          · rcases e54 G with r7_10|b7_10
                                                            · exact Or.inl (fast9 9232305057825 0 1 4 5 8 9 3 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                                            · exact Or.inr (fast10 184272971383585 0 1 2 3 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                                                        · exact Or.inr (fast10 184272400966945 0 1 6 7 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 176575826167585 0 1 6 7 4 5 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                                · exact Or.inr (fast10 141245428663585 0 1 6 7 2 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 129764979415585 0 1 6 7 8 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 150677174117665 0 1 6 7 2 3 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                              · exact Or.inr (fast10 88550471567905 0 1 6 7 11 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                          · exact Or.inr (fast10 130038783580705 0 1 6 9 8 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 148462426539280 1 4 5 3 2 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
                  · exact Or.inr (fast10 94589199357985 0 1 6 7 11 10 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
            · rcases e43 G with r5_7|b5_7
              · rcases e41 G with r4_11|b4_11
                · rcases e42 G with r5_6|b5_6
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 6805652981025 0 1 9 3 2 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_0 G r0_7))
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 88169646538785 0 1 9 3 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 97483996817185 0 1 6 7 11 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 132667350729505 0 1 2 3 5 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 132667250459425 0 1 2 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 132668860678945 0 1 2 3 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 94589197261345 0 1 6 7 11 10 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 94559132949025 0 1 6 7 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 95138944686625 0 1 6 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_559 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (r0_7 : G.red 0 7) (r4_8 : G.red 4 8) (b5_9 : G.blue 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e19 G with r1_11|b1_11
    · rcases e4 G with r0_6|b0_6
      · rcases e34 G with r3_10|b3_10
        · exact Or.inl (fast9 167276175455760 1 9 8 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
        · rcases e15 G with r1_7|b1_7
          · rcases e46 G with r5_10|b5_10
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 7920077309985 0 1 9 8 4 5 10 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_2 G r2_10) r2_6 (r6_0 G r0_6))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 225888790305 0 1 9 8 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 57207225188385 0 1 11 10 5 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 169696427188480 2 3 4 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
            · rcases e32 G with r3_8|b3_8
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 223497180705 0 1 9 8 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 57200525801505 0 1 11 10 4 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 52802483484705 0 1 11 5 4 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 28244923425 0 1 6 2 3 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 57204820960545 0 1 11 10 2 3 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_4 G r4_8) r4_6 (r6_0 G r0_6))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 52804878554145 0 1 11 2 3 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 298903103265 0 1 4 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 653422711905 0 7 6 2 3 1 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_1 G r1_3) r1_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 167568153590305 0 1 3 5 4 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                              · rcases e33 G with r3_9|b3_9
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 649418145825 0 1 7 6 5 4 8 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_3 G r3_8) r3_9 (r9_0 G r0_9))
                                  · exact Or.inr (fast10 131943094262305 0 1 4 5 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 95137825004065 0 1 4 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 225872205345 0 1 9 8 3 2 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) r4_7 (r7_0 G r0_7))
                            · exact Or.inr (fast10 132668859953665 0 2 3 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 96758154107425 0 1 6 7 11 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · rcases e2 G with r0_4|b0_4
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 57546522427425 0 1 11 10 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 516269106465 0 1 7 6 2 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 225855244065 0 1 9 8 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 151066921664625 0 6 5 4 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e37 G with r4_7|b4_7
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 57177129092385 0 1 11 10 2 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_5 G r5_6) (r5_4 G) r4_7 (r7_0 G r0_7))
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 52779082597665 0 1 11 3 2 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_7 (r7_0 G r0_7))
                                    · rcases e48 G with r6_8|b6_8
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 113539759079505 0 4 8 9 1 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e1 G with r0_3|b0_3
                                          · exact Or.inl (fast9 223462397985 0 1 9 8 4 5 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                          · rcases e40 G with r4_10|b4_10
                                            · exact Or.inl (fast9 74112210960465 0 4 10 11 1 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                            · rcases e30 G with r3_6|b3_6
                                              · rcases e24 G with r2_8|b2_8
                                                · exact Or.inl (fast9 225872209185 0 1 9 8 2 3 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_4 G r4_6) r4_7 (r7_0 G r0_7))
                                                · rcases e10 G with r1_2|b1_2
                                                  · exact Or.inl (fast9 290313107025 0 4 8 9 1 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_8 (r8_9 G) (r9_1 G r1_9) r1_2 (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                                  · exact Or.inr (fast10 167486551466785 0 1 2 8 9 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                              · rcases e16 G with r1_8|b1_8
                                                · rcases e13 G with r1_5|b1_5
                                                  · rcases e6 G with r0_8|b0_8
                                                    · rcases e25 G with r2_9|b2_9
                                                      · exact Or.inl (fast9 589856769825 0 1 5 4 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_0 G r0_8))
                                                      · rcases e11 G with r1_3|b1_3
                                                        · exact Or.inl (fast9 588480931185 0 4 5 6 2 3 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) (r8_0 G r0_8))
                                                        · exact Or.inr (fast10 113903941990945 0 1 3 6 7 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 7259912876545 0 2 3 6 7 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                                  · exact Or.inr (fast10 111052691118625 0 1 5 4 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                                · exact Or.inr (fast10 150922835548705 0 1 8 9 3 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 169696426996225 0 2 3 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169687722177025 0 2 3 8 9 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 169696309768225 0 1 4 5 9 8 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e20 G with r2_4|b2_4
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 57176057448225 0 1 11 10 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e18 G with r1_10|b1_10
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 73669829678625 0 1 10 11 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 590107313265 0 5 4 2 6 7 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) (r7_1 G r1_7) r1_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 132604519002625 0 2 3 5 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 3815094917665 0 1 10 7 6 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 111340460581120 2 3 8 9 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                          · exact Or.inr (fast10 130105458307585 0 2 3 8 9 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                    · exact Or.inr (fast10 95040168827425 0 1 6 7 11 10 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · rcases e42 G with r5_6|b5_6
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 225855244065 0 1 9 8 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                    · exact Or.inr (fast10 95138904420865 0 2 3 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 111069877645825 0 2 3 8 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 76373922191905 0 1 7 11 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 148806024835585 0 2 3 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · rcases e28 G with r3_4|b3_4
      · exact Or.inl (fast9 225888790305 0 1 9 8 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
      · exact Or.inr (fast10 57608404245025 0 1 11 10 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
  · rcases e19 G with r1_11|b1_11
    · rcases e28 G with r3_4|b3_4
      · rcases e13 G with r1_5|b1_5
        · rcases e4 G with r0_6|b0_6
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 57546522427425 0 1 11 10 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 225637132065 0 1 9 8 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e6 G with r0_8|b0_8
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 92398478164065 0 6 7 10 11 1 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11) r1_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 113475586424865 0 1 9 8 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 151003299512385 0 6 7 1 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 515550500385 0 1 5 4 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 444935196705 0 1 5 4 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 92391595180065 0 1 5 10 11 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 70813678239825 0 5 4 11 1 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_1 G r1_11) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e16 G with r1_8|b1_8
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 588998006385 0 7 6 4 3 2 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 113903952462625 0 1 2 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 150922846012705 0 1 8 9 2 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 169327060014625 0 1 4 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169696426996225 0 2 3 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 6005245123105 0 1 7 6 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e32 G with r3_8|b3_8
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 57177155265825 0 1 11 10 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 509359706145 0 1 5 4 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 99546188488960 2 3 5 4 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_2 G b2_10))
                        · exact Or.inr (fast10 132231747477760 2 3 8 9 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                      · exact Or.inr (fast10 95076234830080 2 3 5 4 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 151067472167025 0 7 6 4 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 169541808182785 0 8 9 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 148806024835585 0 2 3 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 130041026447905 0 1 5 9 8 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
      · exact Or.inr (fast10 148806025027840 2 3 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
    · rcases e28 G with r3_4|b3_4
      · rcases e54 G with r7_10|b7_10
        · rcases e4 G with r0_6|b0_6
          · rcases e39 G with r4_9|b4_9
            · rcases e48 G with r6_8|b6_8
              · rcases e15 G with r1_7|b1_7
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 92394299523105 0 1 7 10 11 5 4 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_0 G r0_6))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 92359933589025 0 1 7 10 11 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 r4_6 (r6_0 G r0_6))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 92802315190305 0 1 7 10 11 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_0 G r0_6))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 92866739699745 0 1 7 10 11 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 113458154852385 0 1 9 4 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 7922218524705 0 1 9 8 4 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 92875329503265 0 1 7 10 11 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 62015038331425 0 1 11 4 5 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 59669989530145 0 1 11 9 8 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 95138954740225 0 2 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 76373922191905 0 1 7 11 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 53284530330145 0 1 11 7 6 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 57608405228065 0 1 11 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 57608571488545 0 1 11 10 8 9 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_0 G b0_6))
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 225888920865 0 1 9 8 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e2 G with r0_4|b0_4
            · rcases e12 G with r1_4|b1_4
              · rcases e48 G with r6_8|b6_8
                · rcases e33 G with r3_9|b3_9
                  · rcases e3 G with r0_5|b0_5
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 436274952225 0 1 4 6 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_0 G r0_7))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e14 G with r1_6|b1_6
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 433868470305 0 1 4 6 8 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_0 G r0_5))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 92947387479585 0 1 4 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 76454763589665 0 1 6 11 10 4 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e13 G with r1_5|b1_5
                                    · exact Or.inl (fast9 444935196705 0 1 5 4 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 130041278106145 0 1 5 9 8 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                              · exact Or.inr (fast10 53439149143585 0 1 11 7 6 2 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 6005496781345 0 1 6 7 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 434674102305 0 1 7 6 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 76455525878305 0 1 7 11 10 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57828893001505 0 1 11 10 7 6 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e42 G with r5_6|b5_6
                      · rcases e3 G with r0_5|b0_5
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 92801502216225 0 1 4 10 11 9 8 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_0 G r0_5))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 442525500705 0 1 4 3 2 9 8 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_0 G r0_5))
                              · rcases e41 G with r4_11|b4_11
                                · rcases e13 G with r1_5|b1_5
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 76308827799585 0 1 4 11 10 9 8 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_0 G r0_5))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 444936167505 0 3 4 5 1 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 59671993952545 0 1 11 9 8 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 130041026447905 0 1 5 9 8 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                · exact Or.inr (fast10 97201991983360 2 3 5 4 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                            · exact Or.inr (fast10 59671993948705 0 1 11 9 8 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 57794533295905 0 1 11 10 7 6 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_0 G b0_5))
                      · exact Or.inr (fast10 57725810678305 0 1 11 10 7 6 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57763021814305 0 1 11 10 4 5 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                · exact Or.inr (fast10 53284530330145 0 1 11 7 6 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 8068251453985 0 1 4 5 9 8 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
            · exact Or.inr (fast10 53357546440225 0 1 11 7 6 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 57608404245025 0 1 11 10 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
end WildCycles.Offset
