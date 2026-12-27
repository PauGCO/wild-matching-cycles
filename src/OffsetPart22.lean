import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_457 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (r3_8 : G.red 3 8) (b2_5 : G.blue 2 5) (b6_10 : G.blue 6 10) (r7_9 : G.red 7 9) (b3_11 : G.blue 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · rcases e2 G with r0_4|b0_4
    · rcases e37 G with r4_7|b4_7
      · rcases e10 G with r1_2|b1_2
        · exact Or.inl (fast9 435805569825 0 1 2 3 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
        · rcases e48 G with r6_8|b6_8
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 105568015041825 0 1 8 3 2 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 129757405070625 0 1 8 3 2 10 11 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_0 G r0_4))
              · rcases e5 G with r0_7|b0_7
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 148449444298785 0 1 8 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 92374418522145 0 1 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 111276026560545 0 1 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e43 G with r5_7|b5_7
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 15410349345 0 1 8 3 2 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 92373631107105 0 1 8 10 11 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 92373472872225 0 1 8 10 11 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_0 G r0_4))
                                    · exact Or.inr (fast10 150839423756065 0 1 9 5 4 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 150839424742945 0 1 9 4 5 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                · exact Or.inr (fast10 111259420751905 0 1 9 5 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 148641675254305 0 1 9 5 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 167423851366945 0 1 5 9 8 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                · rcases e28 G with r3_4|b3_4
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 427215635745 0 1 8 3 2 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · exact Or.inr (fast10 132219111761185 0 1 5 9 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 131944235229985 0 1 2 5 4 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 148730526341665 0 1 5 9 8 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 148435516037665 0 1 5 4 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · rcases e15 G with r1_7|b1_7
      · rcases e48 G with r6_8|b6_8
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 75893004828705 0 1 7 11 10 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
          · rcases e37 G with r4_7|b4_7
            · rcases e29 G with r3_5|b3_5
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 131980591322640 1 7 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 590394765840 1 2 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 8835340461840 1 7 6 4 5 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_1 G r1_8))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 361692106785 0 1 7 8 9 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 290186618145 0 1 8 9 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 582292365345 0 1 6 4 5 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                · exact Or.inr (fast10 92908792997665 0 1 6 10 11 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 131944233985345 0 4 5 1 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 4979571688225 0 1 2 10 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 95107883352865 0 1 2 3 11 10 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · rcases e49 G with r6_9|b6_9
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167569038508065 0 1 7 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 141027758711040 2 3 8 9 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_2 G r2_7))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 57763675111440 1 7 11 10 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_1 G r1_8))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 289726175265 0 1 8 9 6 4 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_7 (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 371850442785 0 1 4 6 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_0 G r0_7))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 10411911217185 0 1 7 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 15410349345 0 1 8 3 2 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e40 G with r4_10|b4_10
                                          · exact Or.inl (fast9 148724332757025 0 1 8 9 6 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                          · rcases e17 G with r1_9|b1_9
                                            · exact Or.inl (fast9 76100646500385 0 1 9 11 10 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_0 G r0_7))
                                            · rcases e24 G with r2_8|b2_8
                                              · rcases e44 G with r5_8|b5_8
                                                · rcases e34 G with r3_10|b3_10
                                                  · exact Or.inl (fast9 130307428733985 0 1 8 2 3 10 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_0 G r0_7))
                                                  · rcases e57 G with r8_11|b8_11
                                                    · rcases e26 G with r2_10|b2_10
                                                      · exact Or.inl (fast9 111547145782305 0 1 8 2 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                                      · rcases e38 G with r4_8|b4_8
                                                        · rcases e18 G with r1_10|b1_10
                                                          · exact Or.inl (fast9 3661837565985 0 1 10 8 9 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                                          · rcases e54 G with r7_10|b7_10
                                                            · rcases e31 G with r3_7|b3_7
                                                              · rcases e6 G with r0_8|b0_8
                                                                · rcases e10 G with r1_2|b1_2
                                                                  · exact Or.inl (fast9 589870547745 0 1 2 3 7 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                                                  · rcases e11 G with r1_3|b1_3
                                                                    · exact Or.inl (fast9 589870543905 0 1 3 2 7 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_4 G r4_7) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                                                    · rcases e28 G with r3_4|b3_4
                                                                      · exact Or.inl (fast9 589333681185 0 1 7 2 3 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                                                      · exact Or.inr (fast10 186023762290465 0 1 9 5 4 3 2 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                                                                · exact Or.inr (fast10 93020410308385 0 1 4 10 11 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                                                              · exact Or.inr (fast10 185819482776865 0 1 4 5 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                                            · exact Or.inr (fast10 167127751566625 0 1 4 5 2 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                                        · exact Or.inr (fast10 186178248869665 0 1 4 8 9 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 132310766950945 0 1 4 5 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                                · exact Or.inr (fast10 150856437233185 0 1 9 8 5 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 169694162290465 0 1 4 5 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 113593433696545 0 1 4 5 9 11 10 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 148435517020705 0 1 4 5 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e25 G with r2_9|b2_9
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 9931373901345 0 1 4 6 7 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 r8_10 (r10_0 G r0_10))
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 654244541985 0 1 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e20 G with r2_4|b2_4
                                        · rcases e34 G with r3_10|b3_10
                                          · exact Or.inl (fast9 6006914564880 1 4 2 3 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 158765731169040 1 4 2 3 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_1 G r1_11))
                                            · rcases e10 G with r1_2|b1_2
                                              · exact Or.inl (fast9 111069868143120 1 2 3 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_1 G r1_4))
                                              · exact Or.inr (fast10 131944233985345 0 4 5 1 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 131944234116385 0 1 5 4 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 132219111761185 0 1 5 9 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 131944235099425 0 1 4 5 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 186188849754625 0 2 3 5 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e11 G with r1_3|b1_3
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 111069868139280 1 3 2 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_1 G r1_4))
                          · exact Or.inr (fast10 186115834250785 0 1 5 9 8 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 75868292134945 0 1 3 11 10 6 7 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) b2_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 185819482773025 0 1 4 5 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e10 G with r1_2|b1_2
                  · rcases e44 G with r5_8|b5_8
                    · rcases e6 G with r0_8|b0_8
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 111091342394145 0 1 2 3 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 158349124842000 1 2 3 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 40106410785 0 1 2 3 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                            · exact Or.inr (fast10 57726098624545 0 1 11 10 3 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 113911260009505 0 1 5 2 3 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 148794950851105 0 1 5 8 9 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 95107883352865 0 1 2 3 11 10 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 113252251620385 0 1 5 2 3 11 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
        · exact Or.inr (fast10 148730526341665 0 1 5 9 8 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 111051556943905 0 1 7 6 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
  · rcases e2 G with r0_4|b0_4
    · rcases e15 G with r1_7|b1_7
      · rcases e40 G with r4_10|b4_10
        · rcases e4 G with r0_6|b0_6
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 297309595425 0 1 7 9 8 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 76374048571425 0 1 7 11 10 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
              · exact Or.inr (fast10 113911259157520 1 5 4 2 3 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_1 G b1_8))
          · exact Or.inr (fast10 150921028859425 0 1 8 9 5 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
        · exact Or.inr (fast10 148721838234145 0 1 8 9 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 93020997314320 1 7 6 10 11 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_1 G b1_8))
    · rcases e15 G with r1_7|b1_7
      · rcases e4 G with r0_6|b0_6
        · rcases e40 G with r4_10|b4_10
          · rcases e58 G with r9_10|b9_10
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 8130524627745 0 1 2 3 8 9 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
              · rcases e43 G with r5_7|b5_7
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 7113426665505 0 1 7 5 4 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                  · exact Or.inr (fast10 148730526341665 0 1 5 9 8 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 94560275022625 0 1 2 3 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 111338447337505 0 1 8 9 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 150920861742625 0 1 8 9 5 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
        · exact Or.inr (fast10 150921028859425 0 1 8 9 5 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
      · exact Or.inr (fast10 111051556943905 0 1 7 6 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))

theorem b910_458 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (r3_8 : G.red 3 8) (b2_5 : G.blue 2 5) (b6_10 : G.blue 6 10) (b7_9 : G.blue 7 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · rcases e16 G with r1_8|b1_8
    · rcases e9 G with r0_11|b0_11
      · rcases e20 G with r2_4|b2_4
        · exact Or.inl (fast9 158344824636705 0 1 8 3 2 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
        · rcases e34 G with r3_10|b3_10
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 87975553155105 0 1 8 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e27 G with r2_11|b2_11
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 161991251861760 2 3 10 8 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                · rcases e31 G with r3_7|b3_7
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 158344543567905 0 1 8 5 4 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_0 G r0_11))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 158619131738145 0 1 8 9 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 105568015041825 0 1 8 3 2 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e30 G with r3_6|b3_6
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 158617555199265 0 1 8 9 2 3 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 167138743959585 0 1 8 3 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 113903338013985 0 1 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 158344011005985 0 1 8 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                          · rcases e33 G with r3_9|b3_9
                                            · exact Or.inl (fast9 167569021489185 0 1 7 6 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                            · exact Or.inr (fast10 76418041027105 0 1 5 11 10 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 158344011005985 0 1 8 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 111670029978145 0 1 7 6 10 11 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 57657346557985 0 1 11 10 6 7 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 362509142305 0 1 5 8 9 7 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_0 G b0_4))
                            · exact Or.inr (fast10 167488276529185 0 1 5 8 9 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                      · exact Or.inr (fast10 3742334781985 0 1 10 6 7 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e48 G with r6_8|b6_8
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 158344829878305 0 1 8 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e19 G with r1_11|b1_11
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 167140061640225 0 1 8 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 146525225248545 0 1 8 9 10 3 2 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 105568015041825 0 1 8 3 2 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 161924671537185 0 1 10 9 8 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 75868285864225 0 1 5 11 10 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_0 G b0_4))
                                  · exact Or.inr (fast10 132313601277985 0 1 5 4 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 57176310249505 0 1 11 10 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 3712269916705 0 1 10 6 7 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 371635558945 0 1 5 4 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 6942935521825 0 1 5 4 9 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · rcases e44 G with r5_8|b5_8
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 158349124841505 0 1 3 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 95178750702625 0 1 3 2 11 10 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_0 G b0_5))
                · exact Or.inr (fast10 167488275876385 0 1 5 8 9 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · rcases e44 G with r5_8|b5_8
            · rcases e12 G with r1_4|b1_4
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 106207360806945 0 1 4 6 7 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
                · exact Or.inr (fast10 8386329732385 0 1 5 4 2 3 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 9141422889505 0 1 4 5 9 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 9158601513505 0 1 5 8 9 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · rcases e28 G with r3_4|b3_4
        · rcases e33 G with r3_9|b3_9
          · rcases e24 G with r2_8|b2_8
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 87975553155105 0 1 8 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · rcases e11 G with r1_3|b1_3
                · rcases e38 G with r4_8|b4_8
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 129766145405985 0 1 3 2 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 75894622728225 0 1 3 11 10 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 111069868142625 0 1 3 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 111069868139280 1 3 2 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_1 G r1_4))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 73707385462800 1 3 10 11 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_1 G r1_8))
                              · exact Or.inr (fast10 186253274447905 0 1 4 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 132187903238400 2 3 9 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                          · exact Or.inr (fast10 9141421906465 0 1 5 4 9 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 186253273464865 0 1 5 4 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186231800476705 0 1 3 2 5 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186253273203745 0 1 5 2 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186231798387745 0 1 5 2 3 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186231800738305 0 2 3 4 5 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e2 G with r0_4|b0_4
      · rcases e47 G with r5_11|b5_11
        · rcases e34 G with r3_10|b3_10
          · rcases e17 G with r1_9|b1_9
            · exact Or.inl (fast9 129965719375905 0 1 9 8 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
            · rcases e27 G with r2_11|b2_11
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 78718163903745 0 4 5 11 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e31 G with r3_7|b3_7
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 129763855909665 0 1 2 3 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 161989096055040 2 3 10 8 9 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 123146435384865 0 1 6 7 3 2 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 113903405441280 2 3 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 165507437502720 2 3 7 6 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 167568958890240 2 3 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                                    · rcases e1 G with r0_3|b0_3
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 129764661215265 0 1 7 3 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 111532593121825 0 1 7 6 10 11 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 92771352815905 0 1 6 10 11 9 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 94848037161505 0 1 8 9 11 10 6 7 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_0 G b0_2))
                          · exact Or.inr (fast10 113939447087905 0 1 2 5 4 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 7985797007905 0 1 8 9 7 6 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e59 G with r9_11|b9_11
                      · rcases e40 G with r4_10|b4_10
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 123579103003425 0 1 2 3 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 60498918331425 0 1 11 2 3 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 6887102781985 0 1 8 9 5 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 7985797007905 0 1 8 9 7 6 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                      · exact Or.inr (fast10 167814693409825 0 1 5 2 3 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                    · exact Or.inr (fast10 57863503378465 0 1 11 10 6 7 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_9 (b9_0 G b0_9))
              · rcases e52 G with r7_8|b7_8
                · rcases e1 G with r0_3|b0_3
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 148461249073185 0 1 4 6 7 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                    · exact Or.inr (fast10 167471097252385 0 1 4 5 9 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                  · exact Or.inr (fast10 148710393686305 0 1 5 9 7 6 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 167423851366945 0 1 5 9 8 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · rcases e39 G with r4_9|b4_9
            · rcases e5 G with r0_7|b0_7
              · rcases e51 G with r6_11|b6_11
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 436342309665 0 1 2 3 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 123444205412385 0 1 4 9 8 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 9141422889505 0 1 4 5 9 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 132217719265825 0 1 5 9 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 9086696453665 0 1 8 9 5 2 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 9141421906465 0 1 5 4 9 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 148723284838945 0 1 8 9 7 6 10 11 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_0 G b0_2))
      · rcases e47 G with r5_11|b5_11
        · rcases e26 G with r2_10|b2_10
          · rcases e30 G with r3_6|b3_6
            · rcases e9 G with r0_11|b0_11
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 150922835861760 2 3 8 9 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                · rcases e31 G with r3_7|b3_7
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 133076145742080 2 3 7 6 4 5 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10))
                    · exact Or.inr (fast10 76430932836385 0 1 8 11 10 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 115964172837120 2 3 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10))
                    · exact Or.inr (fast10 94835146005025 0 1 5 9 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 186253273333825 0 4 5 1 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 289215772705 0 1 8 9 7 6 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 7985797138465 0 1 8 9 7 6 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_2 G b2_10) b2_5 (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 148723284838945 0 1 8 9 7 6 10 11 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_0 G b0_2))
  · exact Or.inr (fast10 148710393682465 0 1 5 9 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))

theorem b910_459 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (b3_8 : G.blue 3 8) (r6_9 : G.red 6 9) (r4_10 : G.red 4 10) (r4_11 : G.red 4 11) (r0_5 : G.red 0 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · exact Or.inl (fast9 123434769580065 0 1 8 9 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
  · rcases e15 G with r1_7|b1_7
    · exact Or.inl (fast9 8066830958625 0 1 7 6 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
    · rcases e17 G with r1_9|b1_9
      · exact Or.inl (fast9 113457275338785 0 1 9 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
      · rcases e37 G with r4_7|b4_7
        · rcases e50 G with r6_10|b6_10
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 57608523743265 0 1 11 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 113903944269825 0 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e22 G with r2_6|b2_6
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 123147006784545 0 1 3 2 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 113251116909345 0 1 2 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 113251116917505 0 3 2 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 128868497629440 2 3 9 8 10 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 10412446982400 2 3 5 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 131981746832385 0 5 4 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 95139045515520 2 3 4 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 80781190037505 0 5 4 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 169767177826945 0 2 3 4 5 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8) b1_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 95139045515520 2 3 4 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167568235234305 0 5 4 2 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 186105233569825 0 1 8 9 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 80265793996545 0 5 4 11 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 169767177823105 0 3 2 4 5 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8) b1_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 57681419786785 0 1 11 10 3 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                · rcases e34 G with r3_10|b3_10
                  · rcases e28 G with r3_4|b3_4
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 95147601895680 2 3 4 7 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_2 G r2_8))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 80781190037505 0 5 4 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 169477094262145 0 9 8 3 2 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 148805922258945 0 5 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · exact Or.inr (fast10 290603825185 0 1 8 9 5 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 148805922258945 0 5 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                    · exact Or.inr (fast10 130468808774785 0 7 6 2 3 10 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e27 G with r2_11|b2_11
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167569308975105 0 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 186180255625825 0 2 3 8 9 1 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 132167571101200 1 5 9 8 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
        · rcases e30 G with r3_6|b3_6
          · rcases e27 G with r2_11|b2_11
            · rcases e4 G with r0_6|b0_6
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 87962668250145 0 1 3 2 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 92908885865985 0 5 4 10 11 2 3 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_0 G r0_6))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e48 G with r6_8|b6_8
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 123147006788385 0 1 2 3 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 8349485848065 0 5 4 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 95137973679105 0 5 3 2 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 129742432388385 0 1 6 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 516526807585 0 1 6 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 581266872865 0 1 5 4 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 165223156097280 2 3 6 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_2 G r2_11))
                      · exact Or.inr (fast10 95284390758160 1 7 4 5 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (fast10 363368821345 0 2 3 8 9 1 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 80781190037505 0 5 4 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e33 G with r3_9|b3_9
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 128868497629440 2 3 9 8 10 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                  · exact Or.inr (fast10 169532681685025 0 1 9 5 4 7 6 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169737918380065 0 1 7 4 5 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 289781750305 0 1 8 9 5 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))

theorem b910_460 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (b3_8 : G.blue 3 8) (r6_9 : G.red 6 9) (r4_10 : G.red 4 10) (r4_11 : G.red 4 11) (b0_5 : G.blue 0 5) (r3_7 : G.red 3 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e21 G with r2_5|b2_5
  · exact Or.inl (fast9 8066830967040 2 3 7 6 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
  · rcases e29 G with r3_5|b3_5
    · exact Or.inl (fast9 148805922263040 3 5 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7))
    · rcases e20 G with r2_4|b2_4
      · exact Or.inl (fast9 148804309950720 2 3 7 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
      · rcases e19 G with r1_11|b1_11
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 58783472812065 0 1 11 4 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 166396495929600 2 3 7 6 9 8 10 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_11 (r11_2 G r2_11))
            · rcases e17 G with r1_9|b1_9
              · rcases e50 G with r6_10|b6_10
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 167294395242000 1 9 6 7 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 146460365094945 0 1 9 8 10 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_0 G r0_4))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e48 G with r6_8|b6_8
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 167264649691920 1 9 2 3 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 8350574457360 1 2 3 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 133265940283425 0 1 9 8 6 7 11 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_4 G r4_11) r4_10 (r10_0 G r0_10))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 162880316309520 1 9 8 10 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                                · exact Or.inr (fast10 169694749292545 0 7 6 5 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 162880315326480 1 9 8 10 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                          · exact Or.inr (fast10 92396174997025 0 1 5 10 11 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 150932133275425 0 1 5 9 8 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                · exact Or.inr (fast10 132167571101185 0 5 9 8 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
              · rcases e50 G with r6_10|b6_10
                · rcases e8 G with r0_10|b0_10
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 63187665027105 0 1 11 4 5 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 226182518305 0 1 9 8 3 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 169548135749665 0 1 9 8 3 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 132150393329185 0 1 9 5 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
        · rcases e58 G with r9_10|b9_10
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 113838980931840 2 3 7 6 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
            · rcases e34 G with r3_10|b3_10
              · rcases e52 G with r7_8|b7_8
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 166396495929600 2 3 7 6 9 8 10 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_11 (r11_2 G r2_11))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 113251191374625 0 1 2 3 7 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 92940559122465 0 1 4 10 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 150921483325440 3 7 8 9 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10))
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 113474529656865 0 1 9 8 7 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e50 G with r6_10|b6_10
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e8 G with r0_10|b0_10
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 148870315311105 0 6 4 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                      · rcases e16 G with r1_8|b1_8
                                        · exact Or.inl (fast9 148724332757025 0 1 8 9 6 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 74185192046625 0 1 10 11 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                          · rcases e53 G with r7_9|b7_9
                                            · rcases e15 G with r1_7|b1_7
                                              · exact Or.inl (fast9 150994776686625 0 1 7 8 9 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                                              · exact Or.inr (fast10 169694749292560 1 7 6 5 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                                            · exact Or.inr (fast10 509115323425 0 1 4 2 3 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 169694162286625 0 1 4 5 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 509650097185 0 1 4 2 3 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 132164895135265 0 1 9 8 3 2 11 10 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_0 G b0_5))
                              · exact Or.inr (fast10 113475344925985 0 1 9 8 2 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                    · rcases e43 G with r5_7|b5_7
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 7177851183360 2 3 7 5 4 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 151076098805760 3 7 5 4 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 3661837574400 2 3 10 8 9 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7))
                              · exact Or.inr (fast10 53139925399585 0 1 11 8 9 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 131969751995425 0 1 5 2 3 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 53285956375585 0 1 11 2 3 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e50 G with r6_10|b6_10
                  · rcases e4 G with r0_6|b0_6
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 113251191374625 0 1 2 3 7 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 113903405441280 2 3 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 150930039705600 3 7 6 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 128932922130465 0 1 8 9 10 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_4 G r4_10) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 128868497621025 0 1 9 8 10 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e26 G with r2_10|b2_10
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 128645159334945 0 1 3 2 10 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_4 G r4_10) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e30 G with r3_6|b3_6
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 5499861038625 0 1 4 5 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                            · rcases e59 G with r9_11|b9_11
                                              · exact Or.inl (fast9 115964989743360 2 3 7 6 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10))
                                              · rcases e8 G with r0_10|b0_10
                                                · rcases e22 G with r2_6|b2_6
                                                  · rcases e18 G with r1_10|b1_10
                                                    · rcases e42 G with r5_6|b5_6
                                                      · rcases e38 G with r4_8|b4_8
                                                        · exact Or.inl (fast9 126742488809505 0 1 10 9 8 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                                        · rcases e15 G with r1_7|b1_7
                                                          · exact Or.inl (fast9 9896519484705 0 1 7 3 2 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                          · rcases e48 G with r6_8|b6_8
                                                            · rcases e33 G with r3_9|b3_9
                                                              · exact Or.inl (fast9 74184168333345 0 1 10 11 7 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                                              · rcases e14 G with r1_6|b1_6
                                                                · rcases e39 G with r4_9|b4_9
                                                                  · exact Or.inl (fast9 98373055414305 0 1 6 7 11 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                                  · rcases e6 G with r0_8|b0_8
                                                                    · exact Or.inl (fast9 8286652879905 0 1 6 2 3 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                                    · rcases e7 G with r0_9|b0_9
                                                                      · exact Or.inl (fast9 8351077389345 0 1 6 2 3 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                                      · rcases e27 G with r2_11|b2_11
                                                                        · exact Or.inl (fast9 115448780113185 0 1 6 3 2 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                                        · rcases e37 G with r4_7|b4_7
                                                                          · exact Or.inl (fast9 9897274463265 0 1 6 2 3 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                                          · exact Or.inr (fast10 88405470426145 0 1 3 2 11 9 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                                                · exact Or.inr (fast10 572362496545 0 1 6 7 8 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                                            · rcases e5 G with r0_7|b0_7
                                                              · exact Or.inl (fast9 3301057005345 0 1 10 4 5 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                                                              · exact Or.inr (fast10 518238057505 0 1 3 2 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                                      · exact Or.inr (fast10 53074647357985 0 1 11 9 8 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 74036657354785 0 1 10 11 9 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 53074649454625 0 1 11 9 8 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_0 G b0_5))
                                                · exact Or.inr (fast10 169904616792865 0 1 2 4 5 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 508226517025 0 1 3 6 7 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
                                      · rcases e2 G with r0_4|b0_4
                                        · rcases e14 G with r1_6|b1_6
                                          · rcases e30 G with r3_6|b3_6
                                            · exact Or.inl (fast9 113251099164705 0 1 6 3 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                            · exact Or.inr (fast10 224792246305 0 1 9 8 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 186179087530000 1 6 7 8 9 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
                                        · exact Or.inr (fast10 57754435347745 0 1 11 10 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 9086355666465 0 1 8 9 6 2 3 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                      · rcases e17 G with r1_9|b1_9
                                        · exact Or.inl (fast9 148642711233825 0 1 9 6 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                        · rcases e2 G with r0_4|b0_4
                                          · rcases e14 G with r1_6|b1_6
                                            · exact Or.inl (fast9 148435731305505 0 1 6 2 3 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                            · exact Or.inr (fast10 185835492693520 1 6 7 8 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                                          · exact Or.inr (fast10 57616992209185 0 1 11 10 5 9 8 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_0 G b0_4))
                                    · exact Or.inr (fast10 57765704787745 0 1 11 10 5 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 57619289999905 0 1 11 10 5 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                            · exact Or.inr (fast10 57201727731745 0 1 11 10 7 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 52803748329505 0 1 11 6 7 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 166396495929600 2 3 7 6 9 8 10 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_11 (r11_2 G r2_11))
                      · exact Or.inr (fast10 53294544213025 0 1 11 2 3 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 57206374438945 0 1 11 10 6 7 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
              · exact Or.inr (fast10 57681419786785 0 1 11 10 3 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
          · exact Or.inr (fast10 57543982938145 0 1 11 10 9 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))

theorem b910_461 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (b3_8 : G.blue 3 8) (r6_9 : G.red 6 9) (r4_10 : G.red 4 10) (r4_11 : G.red 4 11) (b0_5 : G.blue 0 5) (b3_7 : G.blue 3 7) (r1_11 : G.red 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · exact Or.inl (fast9 58783472812065 0 1 11 4 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
  · rcases e26 G with r2_10|b2_10
    · rcases e1 G with r0_3|b0_3
      · exact Or.inl (fast9 60474297587745 0 1 11 7 6 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
      · rcases e57 G with r8_11|b8_11
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 133076964614400 2 3 5 4 6 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10))
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 80781190037760 2 5 4 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
            · rcases e12 G with r1_4|b1_4
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 113903942172705 0 1 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 163163777540880 1 3 2 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_1 G r1_11))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151076632461345 0 1 4 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 167470237378320 1 4 7 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 80781191020800 2 4 5 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                            · rcases e50 G with r6_10|b6_10
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 95147601887265 0 1 4 7 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 167568233087760 1 4 2 3 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 92868333142800 1 4 2 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                                    · exact Or.inr (fast10 169832477642785 0 1 7 6 3 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 132305014239265 0 1 3 8 9 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 167568199537680 1 4 6 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 150857814769920 2 6 9 8 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 63189001969920 2 3 11 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                  · exact Or.inr (fast10 169613096027905 0 7 8 9 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 57764995007760 1 4 11 10 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_1 G r1_8))
                                    · exact Or.inr (fast10 169612562355745 0 1 8 9 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169548674717185 0 7 9 8 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 518238057505 0 1 3 2 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 363619366945 0 1 3 8 9 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 80781187940385 0 1 4 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e35 G with r3_11|b3_11
                          · rcases e22 G with r2_6|b2_6
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 63187664052480 2 3 11 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 63189253628160 2 3 11 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                · exact Or.inr (fast10 169687187402785 0 1 3 8 9 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 363082496545 0 1 3 8 9 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e48 G with r6_8|b6_8
                              · rcases e4 G with r0_6|b0_6
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 92940559122465 0 1 4 10 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 169476194928385 0 9 8 7 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169768016707585 0 6 7 4 5 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 727868388385 0 1 3 2 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 11358198771745 0 1 3 8 9 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 169326809592865 0 1 3 2 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e22 G with r2_6|b2_6
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 128868497629440 2 3 9 8 10 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 133042601997345 0 1 3 2 6 7 11 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_10 (r10_0 G r0_10))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 97892026417185 0 1 6 7 11 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 115745124022305 0 1 6 9 8 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 133411398746145 0 1 6 7 9 8 11 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_4 G r4_11) r4_10 (r10_0 G r0_10))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 115745132838945 0 1 6 9 8 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 111706198208545 0 1 4 5 10 11 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                · exact Or.inr (fast10 76456703045665 0 1 3 11 10 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                        · exact Or.inr (fast10 363619365505 0 2 3 8 9 5 4 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e47 G with r5_11|b5_11
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 63187664052480 2 3 11 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 115664886432000 2 8 9 6 7 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10))
                            · exact Or.inr (fast10 169831601243425 0 1 4 5 2 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e53 G with r7_9|b7_9
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 151076884128000 2 3 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 167569558348560 1 3 2 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 151076854759680 2 6 4 5 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 58783221153825 0 1 11 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e20 G with r2_4|b2_4
                                          · rcases e16 G with r1_8|b1_8
                                            · exact Or.inl (fast9 167341673874960 1 8 9 7 6 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) r2_4 r4_10 (r10_11 G) (r11_1 G r1_11))
                                            · exact Or.inr (fast10 298945294945 0 2 3 9 8 1 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 509398438945 0 1 4 2 3 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 169831605421345 0 1 4 3 2 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 131944237188385 0 1 4 3 2 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                            · rcases e50 G with r6_10|b6_10
                              · rcases e42 G with r5_6|b5_6
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 59734564995105 0 1 11 8 9 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast10 582408693025 0 1 4 5 2 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 95041188239905 0 1 4 5 11 10 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 517095004705 0 1 4 5 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 11478455510305 0 1 4 5 2 3 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 518235841825 0 1 4 5 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 169326808360225 0 1 4 5 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 372206958625 0 1 4 5 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e20 G with r2_4|b2_4
          · rcases e50 G with r6_10|b6_10
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 146460365103360 2 3 9 8 10 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_2 G r2_4))
              · rcases e37 G with r4_7|b4_7
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 167568233210640 1 3 2 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 61127417659425 0 1 11 4 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 59962161365025 0 1 11 4 5 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 60474306135585 0 1 11 7 6 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 144398780801280 2 3 10 8 9 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_2 G r2_4))
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 167569306878480 1 2 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_4 r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                                · exact Or.inr (fast10 111630505100065 0 1 2 3 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 144398780801280 2 3 10 8 9 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_2 G r2_4))
                            · exact Or.inr (fast10 94784175765505 0 5 9 8 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e12 G with r1_4|b1_4
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 111671163159585 0 1 4 2 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 131981748928545 0 1 4 5 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 167568233087760 1 4 2 3 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                              · exact Or.inr (fast10 92868621402145 0 1 5 10 11 8 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 111630499420705 0 1 4 5 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 113548894154785 0 1 3 9 8 11 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e8 G with r0_10|b0_10
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 62673320838945 0 1 11 7 6 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 92868476219905 0 2 3 10 11 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_0 G b0_7))
                  · exact Or.inr (fast10 169841532362785 0 1 5 4 7 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 113548603727905 0 1 5 9 8 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
          · rcases e50 G with r6_10|b6_10
            · rcases e8 G with r0_10|b0_10
              · rcases e14 G with r1_6|b1_6
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 97892026417185 0 1 6 7 11 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 98373055414305 0 1 6 7 11 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 150633150104865 0 1 6 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 62673328300065 0 1 11 7 6 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) r4_10 (r10_0 G r0_10))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e46 G with r5_10|b5_10
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 96796809756705 0 1 6 7 11 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                  · rcases e51 G with r6_11|b6_11
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 96311471112225 0 1 6 7 11 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e17 G with r1_9|b1_9
                                        · exact Or.inl (fast9 115656297480225 0 1 9 6 7 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 62672268982305 0 1 11 4 5 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_0 G r0_10))
                                          · exact Or.inr (fast10 662837946145 0 1 5 6 7 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 158374640772385 0 1 5 4 2 3 7 6 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_0 G b0_8))
                                · exact Or.inr (fast10 92865786587425 0 1 5 10 11 8 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 150665845564705 0 1 5 4 2 3 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                          · exact Or.inr (fast10 73691445041185 0 1 10 11 8 5 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 363616175905 0 1 5 8 9 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 507939215905 0 1 6 7 3 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
              · exact Or.inr (fast10 169840730256385 0 7 3 2 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 113548603727905 0 1 5 9 8 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
    · rcases e12 G with r1_4|b1_4
      · rcases e9 G with r0_11|b0_11
        · exact Or.inl (fast9 163163777728545 0 1 4 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
        · rcases e42 G with r5_6|b5_6
          · rcases e52 G with r7_8|b7_8
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 113903942172705 0 1 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e39 G with r4_9|b4_9
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 131981748928545 0 1 4 5 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 130041023496225 0 1 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e57 G with r8_11|b8_11
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150664856666145 0 1 4 5 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 52777722550305 0 1 11 7 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 144398780801280 2 3 10 8 9 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_2 G r2_4))
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 167157526840080 1 4 2 3 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 167497084043280 1 4 5 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_1 G r1_11))
                                    · exact Or.inr (fast10 9095032629025 0 1 5 9 8 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 185818911373345 0 1 5 4 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 113548737943585 0 1 5 9 8 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_0 G b0_7))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 113903945252880 1 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                        · exact Or.inr (fast10 662271575425 0 6 7 3 2 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 186186835720225 0 1 5 4 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186115431626785 0 1 5 9 8 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186187423709185 0 7 6 5 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e22 G with r2_6|b2_6
        · rcases e35 G with r3_11|b3_11
          · rcases e54 G with r7_10|b7_10
            · rcases e59 G with r9_11|b9_11
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 95137974984960 2 3 5 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 60501213323520 2 3 11 4 5 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 60749721903360 2 3 11 9 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 164052836155425 0 1 9 8 10 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 59953604010240 2 3 11 5 4 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                          · exact Or.inr (fast10 113475725596705 0 1 9 8 5 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 186186836703265 0 1 4 5 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 113595983829025 0 1 4 5 9 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_0 G b0_7))
            · exact Or.inr (fast10 10267660613665 0 1 4 5 9 8 3 2 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_0 G b0_7))
          · exact Or.inr (fast10 151002464614945 0 1 4 5 9 8 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
        · exact Or.inr (fast10 372206958625 0 1 4 5 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_462 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (b3_8 : G.blue 3 8) (r6_9 : G.red 6 9) (r4_10 : G.red 4 10) (r4_11 : G.red 4 11) (b0_5 : G.blue 0 5) (b3_7 : G.blue 3 7) (b1_11 : G.blue 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · rcases e50 G with r6_10|b6_10
    · rcases e33 G with r3_9|b3_9
      · exact Or.inl (fast9 146460365103360 2 3 9 8 10 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_2 G r2_4))
      · rcases e26 G with r2_10|b2_10
        · rcases e37 G with r4_7|b4_7
          · rcases e11 G with r1_3|b1_3
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 8349517427745 0 1 3 2 4 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 590138913825 0 1 3 2 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 131981744808720 1 3 2 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 131943157281825 0 1 3 2 4 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 8350859535120 1 3 2 4 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 7699138163745 0 1 3 2 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 4834103730960 1 3 2 10 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_1 G r1_4))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 80781190037760 2 5 4 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                              · exact Or.inr (fast10 726695101825 0 6 7 3 2 5 4 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_1 G b1_4) b1_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 57619575242785 0 1 11 10 5 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e1 G with r0_3|b0_3
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 113455923566625 0 1 9 6 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 7984428521505 0 1 8 9 6 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 113251090470945 0 1 6 4 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 7723223980065 0 1 7 6 4 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 4834103730945 0 3 2 10 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                          · exact Or.inr (fast10 580988318305 0 2 3 7 6 1 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 516564791905 0 2 3 7 6 1 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 63189001969920 2 3 11 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                · rcases e42 G with r5_6|b5_6
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 10412446982400 2 3 5 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 151004409626880 2 4 5 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 4831964627745 0 1 2 10 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 130040923226145 0 1 6 9 8 10 11 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_0 G r0_4))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 80781191020800 2 4 5 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                              · exact Or.inr (fast10 141172411505185 0 1 6 7 8 9 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 130040923234560 2 3 6 9 8 10 11 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_2 G r2_4))
                          · exact Or.inr (fast10 53358083325985 0 1 11 3 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e58 G with r9_10|b9_10
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 133076964614400 2 3 5 4 6 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10))
                        · rcases e54 G with r7_10|b7_10
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 116029665911040 2 3 6 7 4 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_2 G r2_10))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 144479563096320 2 3 10 7 6 9 8 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_2 G r2_4))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 6087696909345 0 1 4 2 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 57837766070305 0 1 11 10 3 7 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_0 G b0_8))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 8286686675745 0 1 2 4 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 95147333517345 0 1 7 4 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 92949115437825 0 4 2 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 92361000104545 0 2 3 10 11 1 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 57837766070305 0 1 11 10 3 7 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 57725810678305 0 1 11 10 7 6 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 57520473283105 0 1 11 10 9 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 53139606641185 0 1 11 8 9 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · rcases e57 G with r8_11|b8_11
            · rcases e58 G with r9_10|b9_10
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 133076964614400 2 3 5 4 6 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10))
                · rcases e14 G with r1_6|b1_6
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 95658636122145 0 1 6 7 11 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 111630646256400 1 3 2 4 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 130395257766945 0 1 6 2 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 127915017765120 2 4 5 10 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                            · exact Or.inr (fast10 57902338834465 0 1 11 10 5 4 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 363082496545 0 1 3 8 9 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                  · exact Or.inr (fast10 516526807585 0 1 6 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 57520356301345 0 1 11 10 9 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 53139489659425 0 1 11 8 9 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · rcases e2 G with r0_4|b0_4
          · rcases e52 G with r7_8|b7_8
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 148667407859745 0 1 9 6 7 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
              · rcases e42 G with r5_6|b5_6
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 62016191013120 2 3 11 7 6 9 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_2 G r2_4))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 132239409610785 0 1 6 9 8 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 132367755313185 0 1 8 7 6 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 149079724335360 2 3 4 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 123581392630785 0 4 3 2 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 127979442274305 0 4 5 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 186325118502160 1 6 7 3 2 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_1 G b1_11))
                              · exact Or.inr (fast10 130032718611745 0 1 8 9 2 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 150920861481505 0 1 8 9 5 4 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                      · exact Or.inr (fast10 149053679621665 0 1 6 7 3 2 10 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_0 G b0_5))
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 148804309942305 0 1 7 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                  · exact Or.inr (fast10 186187423709200 1 7 6 5 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
            · exact Or.inr (fast10 57829329233185 0 1 11 10 2 3 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
          · exact Or.inr (fast10 57754435347745 0 1 11 10 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 57829144686625 0 1 11 10 6 7 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
  · rcases e50 G with r6_10|b6_10
    · rcases e34 G with r3_10|b3_10
      · rcases e14 G with r1_6|b1_6
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 96311471112225 0 1 6 7 11 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e22 G with r2_6|b2_6
            · rcases e46 G with r5_10|b5_10
              · rcases e58 G with r9_10|b9_10
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 96796809756705 0 1 6 7 11 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 95137974984960 2 3 5 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 146237026812705 0 1 2 3 10 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_0 G r0_4))
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 7902815937825 0 1 9 6 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 7709542409505 0 1 8 6 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 9238525596705 0 1 6 2 3 9 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 129744570504225 0 1 6 2 3 10 11 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_0 G r0_4))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 97264954048545 0 1 6 7 11 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 53139489659425 0 1 11 8 9 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 126462721532160 2 3 10 8 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 109431627260160 2 3 10 5 4 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e54 G with r7_10|b7_10
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 7179356623905 0 1 6 2 3 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 53140026529825 0 1 11 8 9 5 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_0 G b0_7))
                                · exact Or.inr (fast10 149161533002785 0 1 5 2 3 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 53138957105185 0 1 11 8 9 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 727866172705 0 1 5 4 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 57543982938145 0 1 11 10 9 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 57900459788065 0 1 11 10 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 727832626465 0 1 5 4 2 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 507939215905 0 1 6 7 3 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
      · exact Or.inr (fast10 57681419786785 0 1 11 10 3 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
    · exact Or.inr (fast10 57176310249505 0 1 11 10 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))

theorem b910_463 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (b3_8 : G.blue 3 8) (r6_9 : G.red 6 9) (r4_10 : G.red 4 10) (b4_11 : G.blue 4 11) (r1_10 : G.red 1 10) (r0_7 : G.red 0 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e58 G with r9_10|b9_10
  · rcases e44 G with r5_8|b5_8
    · exact Or.inl (fast9 3807896666145 0 1 10 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
    · rcases e3 G with r0_5|b0_5
      · exact Or.inl (fast9 148805922258945 0 5 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
      · rcases e11 G with r1_3|b1_3
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 148870277379105 0 1 3 2 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 148436491318305 0 1 3 2 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 148805852869665 0 1 3 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
              · rcases e34 G with r3_10|b3_10
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 94560550597665 0 1 3 2 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 7177041687585 0 1 3 2 4 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 92940558938145 0 1 3 10 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 148436590866465 0 1 3 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e14 G with r1_6|b1_6
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 148805919977505 0 1 3 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 61127132577825 0 1 11 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 53431383381025 0 1 11 2 3 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 728117830945 0 1 5 4 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 140760098367265 0 1 6 7 8 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 94598923029025 0 1 5 4 11 10 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_0 G b0_2))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e52 G with r7_8|b7_8
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 517912998945 0 1 3 2 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 517917192225 0 1 3 5 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                            · rcases e17 G with r1_9|b1_9
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 148436569961505 0 1 3 2 6 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 57692517629985 0 1 11 10 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 53219113077025 0 1 11 4 5 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_0 G b0_6))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 6015470810145 0 1 3 2 10 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 148657419146785 0 1 9 8 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 150929616693025 0 1 5 9 8 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                        · exact Or.inr (fast10 87997877089825 0 1 5 4 11 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 131961162061345 0 1 5 8 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 95210838456865 0 1 5 4 11 10 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
        · rcases e26 G with r2_10|b2_10
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 3301091791905 0 1 10 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 148724332757025 0 1 8 9 6 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
              · rcases e22 G with r2_6|b2_6
                · rcases e34 G with r3_10|b3_10
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 3301091788065 0 1 10 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 3661040228385 0 1 10 8 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 74219573870625 0 1 10 11 5 4 6 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_7 G r7_9) (r7_0 G r0_7))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 3816447558945 0 1 10 3 2 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                            · rcases e50 G with r6_10|b6_10
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 7179356623905 0 1 6 2 3 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 74219568256545 0 1 10 11 3 2 6 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 r6_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 140760094054945 0 1 6 7 8 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 148452703547425 0 1 3 8 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 163829497873185 0 1 2 3 10 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 148642711233825 0 1 9 6 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 161628318815265 0 1 10 2 3 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 148436553000225 0 1 4 6 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                      · rcases e51 G with r6_11|b6_11
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 162064265905185 0 1 10 2 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                                          · rcases e14 G with r1_6|b1_6
                                            · rcases e33 G with r3_9|b3_9
                                              · exact Or.inl (fast9 9240940925985 0 1 6 2 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                              · rcases e8 G with r0_10|b0_10
                                                · rcases e25 G with r2_9|b2_9
                                                  · exact Or.inl (fast9 148805903189025 0 1 6 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                  · rcases e43 G with r5_7|b5_7
                                                    · exact Or.inl (fast9 6599544886305 0 1 6 2 3 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_0 G r0_7))
                                                    · rcases e4 G with r0_6|b0_6
                                                      · rcases e46 G with r5_10|b5_10
                                                        · rcases e20 G with r2_4|b2_4
                                                          · exact Or.inl (fast9 148436542620705 0 1 6 2 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                          · rcases e42 G with r5_6|b5_6
                                                            · rcases e28 G with r3_4|b3_4
                                                              · exact Or.inl (fast9 8798567027745 0 1 6 2 3 4 5 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                                              · rcases e48 G with r6_8|b6_8
                                                                · rcases e39 G with r4_9|b4_9
                                                                  · exact Or.inl (fast9 148805903450145 0 1 6 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                                  · rcases e38 G with r4_8|b4_8
                                                                    · exact Or.inl (fast9 148870327959585 0 1 6 4 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                                    · rcases e35 G with r3_11|b3_11
                                                                      · exact Or.inl (fast9 164926800037665 0 1 6 4 5 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                                      · exact Or.inr (fast10 141026600131105 0 1 8 9 7 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                                                · exact Or.inr (fast10 654568602145 0 1 3 4 5 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                                            · exact Or.inr (fast10 362514299425 0 1 3 8 9 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                                        · exact Or.inr (fast10 76446129429025 0 1 4 11 10 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                                      · exact Or.inr (fast10 582408693025 0 1 4 5 2 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 169758590255905 0 1 2 3 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 362516394625 0 2 3 8 9 7 6 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 158765489865505 0 1 2 3 8 9 7 6 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_5 G b5_11) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 167561448669985 0 1 2 3 8 9 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 167488283226145 0 1 3 8 9 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 162064266166305 0 1 10 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 517101667105 0 1 2 3 6 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e42 G with r5_6|b5_6
                            · rcases e30 G with r3_6|b3_6
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 3301057001505 0 1 10 4 5 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_7 (r7_0 G r0_7))
                                · exact Or.inr (fast10 176365593244705 0 1 3 2 7 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 176365660352545 0 1 3 6 7 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 176284374741025 0 1 3 8 9 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 186231800476705 0 1 3 2 5 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 132229163817505 0 1 8 9 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · rcases e54 G with r7_10|b7_10
                  · rcases e59 G with r9_11|b9_11
                    · rcases e52 G with r7_8|b7_8
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 151141310726400 2 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 151141308637440 2 3 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 109335243128865 0 1 10 4 5 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 162179693171745 0 1 10 2 3 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) r6_9 r9_11 (r11_0 G r0_11))
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 3661837565985 0 1 10 8 9 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                    · exact Or.inr (fast10 175936734053665 0 1 8 3 2 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186113955227425 0 1 5 9 8 3 2 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 290066954785 0 1 8 9 5 4 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 59672531238945 0 1 11 9 8 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 53221243750945 0 1 11 4 5 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 3661837565985 0 1 10 8 9 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                      · exact Or.inr (fast10 88250999245345 0 1 8 9 11 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                  · exact Or.inr (fast10 148435775337505 0 1 3 2 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 150993877023265 0 1 3 8 9 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
  · exact Or.inr (fast10 95073399511585 0 1 5 4 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_464 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (b3_8 : G.blue 3 8) (r6_9 : G.red 6 9) (r4_10 : G.red 4 10) (b4_11 : G.blue 4 11) (r1_10 : G.red 1 10) (b0_7 : G.blue 0 7) (r2_6 : G.red 2 6) (b0_3 : G.blue 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · rcases e3 G with r0_5|b0_5
    · rcases e54 G with r7_10|b7_10
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 7698285868065 0 1 3 2 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
        · rcases e26 G with r2_10|b2_10
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 5499296170785 0 1 2 3 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 7984438052385 0 1 8 9 6 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) r2_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 7697463797025 0 1 7 6 2 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                · rcases e51 G with r6_11|b6_11
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 3659422271265 0 1 10 8 9 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_0 G r0_5))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e48 G with r6_8|b6_8
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 7902816920865 0 1 9 6 2 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 8349485851905 0 5 4 6 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 3805434872865 0 1 10 2 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                · rcases e42 G with r5_6|b5_6
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 3710979167265 0 1 10 2 3 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 60473216623905 0 1 11 6 2 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 3300272915745 0 1 10 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 53221629659425 0 1 11 4 5 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
                                  · exact Or.inr (fast10 436635910945 0 1 2 3 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 169758590255905 0 1 2 3 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 91261203121185 0 1 10 2 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 70886982222625 0 1 2 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 131944236335905 0 1 2 3 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 141101107720225 0 1 3 8 9 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 150993877023265 0 1 3 8 9 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
      · exact Or.inr (fast10 150996561375745 0 2 3 8 9 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
    · rcases e52 G with r7_8|b7_8
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 92940561219840 2 5 4 10 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 3953349641505 0 1 10 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 151004406358800 1 3 2 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_1 G r1_10))
            · rcases e50 G with r6_10|b6_10
              · rcases e54 G with r7_10|b7_10
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 6079143747840 2 3 5 4 10 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 74175562186785 0 1 10 11 7 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 73694549909760 2 3 10 11 7 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e47 G with r5_11|b5_11
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 97892878721280 2 3 4 5 11 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_8 r8_10 (r10_2 G r2_10))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 126462468890880 2 3 10 8 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 115656296505600 2 3 9 6 7 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10))
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e14 G with r1_6|b1_6
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 97856639960865 0 1 4 5 11 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_0 G r0_10))
                                          · rcases e48 G with r6_8|b6_8
                                            · rcases e39 G with r4_9|b4_9
                                              · exact Or.inl (fast9 151004389834785 0 1 6 4 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                              · rcases e30 G with r3_6|b3_6
                                                · rcases e25 G with r2_9|b2_9
                                                  · exact Or.inl (fast9 151004389573665 0 1 6 2 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                                  · rcases e38 G with r4_8|b4_8
                                                    · exact Or.inl (fast9 150655699648545 0 1 6 7 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                                    · rcases e46 G with r5_10|b5_10
                                                      · rcases e17 G with r1_9|b1_9
                                                        · exact Or.inl (fast9 115656296497185 0 1 9 6 7 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                                                        · rcases e42 G with r5_6|b5_6
                                                          · rcases e6 G with r0_8|b0_8
                                                            · exact Or.inl (fast9 129783224620065 0 1 6 2 3 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_0 G r0_8))
                                                            · rcases e4 G with r0_6|b0_6
                                                              · rcases e10 G with r1_2|b1_2
                                                                · exact Or.inl (fast9 150633184641825 0 1 2 3 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                                                · rcases e24 G with r2_8|b2_8
                                                                  · exact Or.inl (fast9 150660792206625 0 1 6 3 2 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                                                  · rcases e59 G with r9_11|b9_11
                                                                    · exact Or.inl (fast9 115964172828705 0 1 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                                                    · rcases e23 G with r2_7|b2_7
                                                                      · exact Or.inl (fast9 10477086197025 0 1 6 3 2 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                                      · exact Or.inr (fast10 88405999651105 0 1 5 4 11 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_0 G b0_7))
                                                              · rcases e23 G with r2_7|b2_7
                                                                · exact Or.inl (fast9 10477086197025 0 1 6 3 2 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                                · exact Or.inr (fast10 509395351585 0 1 3 4 5 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_0 G b0_6))
                                                          · exact Or.inr (fast10 509650220065 0 1 3 2 4 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_0 G b0_7))
                                                      · exact Or.inr (fast10 113975555863585 0 1 3 2 4 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 299194615585 0 1 4 9 8 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 518238057505 0 1 3 2 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 726445545025 0 7 6 1 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 169685571626785 0 1 5 8 9 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 3880122589440 2 3 10 4 5 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e8 G with r0_10|b0_10
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 151141308433185 0 1 2 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e14 G with r1_6|b1_6
                                        · rcases e6 G with r0_8|b0_8
                                          · exact Or.inl (fast9 129783224620065 0 1 6 2 3 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_0 G r0_8))
                                          · rcases e28 G with r3_4|b3_4
                                            · exact Or.inl (fast9 151141308637440 2 3 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                                            · rcases e46 G with r5_10|b5_10
                                              · rcases e33 G with r3_9|b3_9
                                                · exact Or.inl (fast9 10340184118305 0 1 6 2 3 9 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_0 G r0_10))
                                                · rcases e30 G with r3_6|b3_6
                                                  · rcases e20 G with r2_4|b2_4
                                                    · exact Or.inl (fast9 8131506151680 2 3 6 7 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4))
                                                    · rcases e48 G with r6_8|b6_8
                                                      · rcases e9 G with r0_11|b0_11
                                                        · exact Or.inl (fast9 165506615104545 0 1 6 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                                        · rcases e42 G with r5_6|b5_6
                                                          · rcases e38 G with r4_8|b4_8
                                                            · exact Or.inl (fast9 150660796710945 0 1 6 5 4 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                                            · rcases e4 G with r0_6|b0_6
                                                              · rcases e12 G with r1_4|b1_4
                                                                · exact Or.inl (fast9 10477124124705 0 1 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                                · rcases e39 G with r4_9|b4_9
                                                                  · exact Or.inl (fast9 151004389834785 0 1 6 4 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                                                  · rcases e16 G with r1_8|b1_8
                                                                    · exact Or.inl (fast9 94572109661985 0 1 8 7 11 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_6 (r6_0 G r0_6))
                                                                    · rcases e23 G with r2_7|b2_7
                                                                      · exact Or.inl (fast9 151141291656225 0 1 6 2 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                                                      · exact Or.inr (fast10 176211511301665 0 1 8 9 3 2 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_0 G b0_11))
                                                              · exact Or.inr (fast10 509398565665 0 1 2 3 4 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_0 G b0_6))
                                                          · rcases e15 G with r1_7|b1_7
                                                            · exact Or.inl (fast9 10257287907105 0 1 7 8 9 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_0 G r0_10))
                                                            · exact Or.inr (fast10 726727558945 0 1 7 6 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 727869375265 0 1 2 3 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                                  · rcases e37 G with r4_7|b4_7
                                                    · exact Or.inl (fast9 151141291917345 0 1 6 4 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                                    · exact Or.inr (fast10 727552836385 0 1 2 3 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 113975555867425 0 1 2 3 4 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 727010412385 0 4 5 7 6 1 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_6 G) (b6_1 G b1_6) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 5538478179105 0 1 2 3 10 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 151141308445200 1 2 3 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_1 G r1_10))
                                          · exact Or.inr (fast10 169759177457665 0 7 6 3 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169758590255905 0 1 2 3 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                  · rcases e4 G with r0_6|b0_6
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 6079140348705 0 1 2 3 10 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 123581788341025 0 1 2 3 8 9 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
                                    · exact Or.inr (fast10 105916486070305 0 1 3 8 9 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 167632579474465 0 1 3 2 5 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                        · exact Or.inr (fast10 150993877023265 0 1 3 8 9 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                    · exact Or.inr (fast10 141101107720225 0 1 3 8 9 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 150996561375265 0 1 3 8 9 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
              · exact Or.inr (fast10 131944236332065 0 1 3 2 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
      · rcases e27 G with r2_11|b2_11
        · rcases e14 G with r1_6|b1_6
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 80780583789840 1 6 7 11 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10))
            · rcases e50 G with r6_10|b6_10
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 80265195578640 1 6 7 11 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_1 G r1_10))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 161647659720960 2 3 10 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e54 G with r7_10|b7_10
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 96796802053665 0 1 6 7 11 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 96758147937825 0 1 6 7 11 2 3 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_0 G r0_4))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 96311470720545 0 1 6 7 11 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 97857666811425 0 1 6 7 11 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) r2_5 (r5_4 G) r4_10 (r10_0 G r0_10))
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 97857659500065 0 1 6 7 11 2 3 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_4 r4_10 (r10_0 G r0_10))
                                      · rcases e58 G with r9_10|b9_10
                                        · rcases e11 G with r1_3|b1_3
                                          · exact Or.inl (fast9 98372031624225 0 1 3 2 11 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                          · rcases e48 G with r6_8|b6_8
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 115448776787745 0 1 6 4 5 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_0 G r0_10))
                                              · rcases e59 G with r9_11|b9_11
                                                · exact Or.inl (fast9 115809548535585 0 1 6 8 9 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_0 G r0_10))
                                                · exact Or.inr (fast10 123736402834465 0 1 3 2 5 4 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                            · rcases e15 G with r1_7|b1_7
                                              · exact Or.inl (fast9 165223684143120 1 7 6 9 8 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_1 G r1_11))
                                              · exact Or.inr (fast10 434674235425 0 1 7 6 8 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 132602823857185 0 1 5 2 3 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 53367658542625 0 1 11 4 5 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e42 G with r5_6|b5_6
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 163827374506785 0 1 2 3 10 4 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_6 r6_11 (r11_0 G r0_11))
                                      · rcases e20 G with r2_4|b2_4
                                        · rcases e16 G with r1_8|b1_8
                                          · exact Or.inl (fast9 4986581103120 1 2 3 10 4 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_1 G r1_8))
                                          · exact Or.inr (fast10 169621151298145 0 2 3 9 8 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 169685571626785 0 1 5 8 9 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169343421264385 0 2 3 8 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169758590255905 0 1 2 3 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 94599342491425 0 1 5 4 11 10 2 3 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_0 G b0_7))
                      · exact Or.inr (fast10 94594242222625 0 1 5 4 11 10 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 87997273119265 0 1 5 4 11 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 94598923067425 0 1 5 4 11 10 6 7 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_0 G b0_3))
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast9 161991251861760 2 3 10 8 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
            · exact Or.inr (fast10 363620348545 0 2 3 8 9 4 5 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e50 G with r6_10|b6_10
          · rcases e15 G with r1_7|b1_7
            · rcases e4 G with r0_6|b0_6
              · rcases e33 G with r3_9|b3_9
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 76417014461985 0 1 7 11 10 2 3 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_0 G r0_6))
                  · exact Or.inr (fast10 94599342491425 0 1 5 4 11 10 2 3 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_0 G b0_7))
                · exact Or.inr (fast10 88552028534305 0 1 5 4 11 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
              · exact Or.inr (fast10 87997877089825 0 1 5 4 11 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 141099077708065 0 1 7 8 9 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 94598923067425 0 1 5 4 11 10 6 7 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_0 G b0_3))
  · rcases e25 G with r2_9|b2_9
    · rcases e52 G with r7_8|b7_8
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 151004406358800 1 3 2 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_1 G r1_10))
        · rcases e51 G with r6_11|b6_11
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 106207917646080 2 3 5 4 6 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9))
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 113903944270080 2 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
              · rcases e16 G with r1_8|b1_8
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 113263750152225 0 1 8 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 150847959225360 1 8 9 2 3 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 r4_6 r6_11 (r11_10 G) (r10_1 G r1_10))
                    · rcases e17 G with r1_9|b1_9
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 132229259396385 0 1 8 9 2 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 r6_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 10112055378960 1 8 9 2 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_1 G r1_10))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 113474529656865 0 1 9 8 7 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                              · rcases e10 G with r1_2|b1_2
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 80781187756560 1 2 3 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 167350549021200 1 2 9 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_1 G r1_11))
                                    · exact Or.inr (fast10 57684002885665 0 1 11 10 3 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 111053266961185 0 1 2 3 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 131944236332065 0 1 3 2 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 129965720361505 0 1 9 8 3 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                · exact Or.inr (fast10 132229163817505 0 1 8 9 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 141101107720225 0 1 3 8 9 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 92950079353345 0 2 3 10 11 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
    · exact Or.inr (fast10 95210838456865 0 1 5 4 11 10 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))

theorem b910_465 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (b3_8 : G.blue 3 8) (r6_9 : G.red 6 9) (b4_10 : G.blue 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · rcases e27 G with r2_11|b2_11
    · rcases e3 G with r0_5|b0_5
      · exact Or.inl (fast9 57608523743265 0 1 11 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
      · rcases e31 G with r3_7|b3_7
        · rcases e59 G with r9_11|b9_11
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 158910374027520 2 3 7 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_2 G r2_11))
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 167568236355840 2 3 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
              · rcases e14 G with r1_6|b1_6
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 130038775191585 0 1 6 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 123734836925985 0 1 6 7 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 111276462212880 1 6 9 8 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_1 G r1_7))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 165507403629840 1 6 7 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_1 G r1_11))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 167569021804800 2 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                            · rcases e50 G with r6_10|b6_10
                              · rcases e47 G with r5_11|b5_11
                                · rcases e48 G with r6_8|b6_8
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 158626941968640 2 3 7 9 8 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11))
                                    · exact Or.inr (fast10 9093262173985 0 1 7 9 8 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 8818451375905 0 1 7 6 8 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 76381701970465 0 1 5 11 10 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 6159863936545 0 1 7 6 10 2 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 94601831548705 0 1 7 6 11 10 2 3 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 b5_8 (b8_0 G b0_8))
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 167569038516480 2 3 7 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                  · exact Or.inr (fast10 516526807585 0 1 6 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 111566073928225 0 1 5 4 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · rcases e4 G with r0_6|b0_6
          · rcases e52 G with r7_8|b7_8
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 88542512428065 0 1 3 2 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
              · rcases e59 G with r9_11|b9_11
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 158911192899840 2 3 5 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_2 G r2_11))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 59670139502625 0 1 11 9 8 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 70813424296785 0 3 2 11 1 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_1 G r1_11) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 111276026560545 0 1 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 111276311185185 0 1 9 8 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e54 G with r7_10|b7_10
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 78436991238945 0 1 2 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 105777955602465 0 1 9 8 7 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast10 151066892714785 0 1 2 3 8 9 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 105777955602465 0 1 9 8 7 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                                    · rcases e39 G with r4_9|b4_9
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 132187903229985 0 1 9 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 7259845768225 0 1 3 2 7 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 76381701970465 0 1 5 11 10 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 130396559782945 0 1 3 2 7 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                              · exact Or.inr (fast10 131942849262625 0 1 3 2 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 78436991247105 0 3 2 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 78436991238945 0 1 2 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 59671994499105 0 1 11 9 8 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                              · rcases e47 G with r5_11|b5_11
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 53221238264865 0 1 11 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 88542516814080 2 3 4 5 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 88542516805665 0 1 4 5 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 59405991171105 0 1 11 2 3 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                            · rcases e48 G with r6_8|b6_8
                                              · rcases e24 G with r2_8|b2_8
                                                · rcases e53 G with r7_9|b7_9
                                                  · exact Or.inl (fast9 57618479450145 0 1 11 10 7 9 8 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_0 G r0_6))
                                                  · rcases e50 G with r6_10|b6_10
                                                    · rcases e35 G with r3_11|b3_11
                                                      · exact Or.inl (fast9 60501207827745 0 1 11 3 2 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                      · rcases e6 G with r0_8|b0_8
                                                        · exact Or.inl (fast9 61613290094625 0 1 11 5 4 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                        · exact Or.inr (fast10 95219433816865 0 1 2 3 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 10331410285345 0 1 2 3 8 9 7 6 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_0 G b0_4))
                                                · rcases e35 G with r3_11|b3_11
                                                  · rcases e9 G with r0_11|b0_11
                                                    · rcases e15 G with r1_7|b1_7
                                                      · exact Or.inl (fast9 158691357656865 0 1 7 8 9 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                      · rcases e50 G with r6_10|b6_10
                                                        · rcases e42 G with r5_6|b5_6
                                                          · rcases e39 G with r4_9|b4_9
                                                            · exact Or.inl (fast9 53221242765345 0 1 11 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                                            · rcases e30 G with r3_6|b3_6
                                                              · rcases e20 G with r2_4|b2_4
                                                                · exact Or.inl (fast9 123580227068160 2 3 6 7 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                                                · rcases e25 G with r2_9|b2_9
                                                                  · exact Or.inl (fast9 60844805194785 0 1 11 2 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                                  · rcases e41 G with r4_11|b4_11
                                                                    · rcases e21 G with r2_5|b2_5
                                                                      · exact Or.inl (fast9 123580228051200 2 3 6 7 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                                                                      · rcases e14 G with r1_6|b1_6
                                                                        · rcases e7 G with r0_9|b0_9
                                                                          · exact Or.inl (fast9 106207880696865 0 1 6 2 3 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                                                          · rcases e8 G with r0_10|b0_10
                                                                            · exact Or.inl (fast9 115964167345185 0 1 6 2 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                                                            · exact Or.inr (fast10 11502736721185 0 1 7 3 2 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
                                                                        · exact Or.inr (fast10 580955756065 0 1 6 7 3 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                                                    · exact Or.inr (fast10 148794858103585 0 1 2 8 9 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                              · exact Or.inr (fast10 580704097825 0 1 7 6 3 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                                          · exact Or.inr (fast10 362800636705 0 1 2 8 9 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                                        · exact Or.inr (fast10 6151276095265 0 1 7 6 10 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                                    · exact Or.inr (fast10 186251264672545 0 1 2 3 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                                  · exact Or.inr (fast10 132302183686945 0 1 2 8 9 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 581273535265 0 1 2 3 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 130395217937185 0 1 2 3 4 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 581239989025 0 1 2 6 7 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 151066892714785 0 1 2 3 8 9 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                          · exact Or.inr (fast10 111052942776865 0 1 5 4 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 53074672518945 0 1 11 9 8 7 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 9021321467425 0 1 9 8 3 2 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 b7_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 6805246024225 0 1 9 5 4 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 111566073928225 0 1 5 4 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e18 G with r1_10|b1_10
              · rcases e59 G with r9_11|b9_11
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 73667437946145 0 1 10 11 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 76098389409825 0 1 9 11 10 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e35 G with r3_11|b3_11
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 70575061489185 0 1 9 11 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 111276311185185 0 1 9 8 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e50 G with r6_10|b6_10
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 146460364541985 0 1 9 8 10 6 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                  · rcases e9 G with r0_11|b0_11
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 123370939114785 0 1 9 8 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 161991251853345 0 1 10 8 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 164050671535905 0 1 9 8 10 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 371920774945 0 1 5 4 9 8 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 186252338409985 0 2 3 7 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 5533901036065 0 1 5 4 10 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 111052942776865 0 1 5 4 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 126806912927265 0 1 10 8 9 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 111703512873505 0 1 5 4 10 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e26 G with r2_10|b2_10
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 59953599497505 0 1 11 3 2 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                          · exact Or.inr (fast10 132166086909985 0 1 9 8 7 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 9020784600865 0 1 9 8 7 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 111052942776865 0 1 5 4 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 111566073928225 0 1 5 4 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 3743069542945 0 1 10 4 5 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · rcases e10 G with r1_2|b1_2
            · rcases e52 G with r7_8|b7_8
              · rcases e58 G with r9_10|b9_10
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 167606908957200 1 2 3 5 4 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 r9_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 167606904767265 0 1 2 3 4 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 r6_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 167606908945185 0 1 2 5 4 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 r6_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 167633983045665 0 1 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 167569306682145 0 1 2 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 371955300385 0 1 4 5 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 186252103532545 0 6 7 3 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 5942526902305 0 1 5 4 10 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 163163777544720 1 2 3 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_1 G r1_11))
                · exact Or.inr (fast10 4916032909825 0 2 3 10 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · rcases e51 G with r6_11|b6_11
              · rcases e59 G with r9_11|b9_11
                · rcases e54 G with r7_10|b7_10
                  · rcases e37 G with r4_7|b4_7
                    · rcases e9 G with r0_11|b0_11
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 167568236355840 2 3 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 165507974234145 0 1 4 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e53 G with r7_9|b7_9
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 53366952886305 0 1 11 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 662272689505 0 6 7 3 2 1 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_1 G b1_2) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 582406595905 0 5 4 1 2 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 92874379336225 0 1 4 10 11 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 186251264672545 0 1 2 3 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 436383269665 0 1 2 3 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 9159460729345 0 2 3 8 9 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 132375198122785 0 1 2 3 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 131942849266465 0 1 2 3 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
    · rcases e7 G with r0_9|b0_9
      · rcases e11 G with r1_3|b1_3
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 113903874880545 0 1 3 2 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 113903941988385 0 1 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 186251851874560 2 7 6 3 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11))
        · exact Or.inr (fast10 167486551439905 0 1 3 8 9 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
      · exact Or.inr (fast10 111776527320865 0 1 5 4 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 57690007378465 0 1 11 10 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_466 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (b3_8 : G.blue 3 8) (b6_9 : G.blue 6 9) (r4_7 : G.red 4 7) (r1_4 : G.red 1 4) (r6_11 : G.red 6 11) (b0_9 : G.blue 0 9) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e33 G with r3_9|b3_9
  · exact Or.inl (fast9 111276546597120 2 3 9 8 10 11 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_7 (r7_2 G r2_7))
  · rcases e40 G with r4_10|b4_10
    · rcases e1 G with r0_3|b0_3
      · exact Or.inl (fast9 92360956680225 0 1 4 10 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
      · rcases e25 G with r2_9|b2_9
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 130038859637520 1 3 2 9 8 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_1 G r1_4))
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 113902619992320 2 3 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 113903125397760 2 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
              · rcases e54 G with r7_10|b7_10
                · rcases e5 G with r0_7|b0_7
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 129766401441825 0 1 4 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 4834254358305 0 1 4 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 10412410209825 0 1 4 6 7 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 169768338337825 0 1 3 7 6 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 74321809056000 2 3 10 11 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_2 G r2_9))
                      · exact Or.inr (fast10 582661583425 0 2 3 1 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 76448961421345 0 1 5 11 10 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 76417789368865 0 1 5 11 10 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · rcases e47 G with r5_11|b5_11
          · rcases e11 G with r1_3|b1_3
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150634442929185 0 1 3 2 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 8350574453520 1 3 2 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 113285215626000 1 3 2 7 6 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_1 G r1_4))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 129764929643280 1 3 2 7 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 r7_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_1 G r1_4))
                    · exact Or.inr (fast10 572962154785 0 1 5 4 8 7 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
            · rcases e5 G with r0_7|b0_7
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 146460808445985 0 1 9 8 10 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 94560420329505 0 1 4 5 11 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 127558790479905 0 1 8 10 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e52 G with r7_8|b7_8
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 92361399171105 0 1 4 10 11 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 87963451226145 0 1 4 5 11 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) r2_7 (r7_0 G r0_7))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 95140240883745 0 1 4 5 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 163855019999265 0 1 4 5 10 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 127979690852385 0 1 4 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 92773310044705 0 1 5 10 11 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e20 G with r2_4|b2_4
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 131943912133665 0 1 4 2 3 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 130041275154465 0 1 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 95140240883745 0 1 4 5 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 186162793971745 0 1 5 4 9 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186259850167585 0 1 5 4 2 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186232050042145 0 1 5 3 2 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 127979690852385 0 1 4 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 132367754762785 0 1 8 7 6 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 426367293985 0 1 8 7 6 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 95210838456865 0 1 5 4 11 10 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · rcases e38 G with r4_8|b4_8
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 126463573827840 2 3 10 8 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e28 G with r3_4|b3_4
                      · rcases e50 G with r6_10|b6_10
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 8350859408400 1 4 3 2 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 95685835956480 2 3 4 5 11 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_8 G r8_11) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7))
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 111070411956480 2 3 4 8 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_8 r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_2 G r2_7))
                              · exact Or.inr (fast10 92868626624545 0 1 3 10 11 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 130041275162880 2 3 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                          · exact Or.inr (fast10 9142529193505 0 1 5 4 9 2 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e59 G with r9_11|b9_11
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 123735410745600 2 3 5 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 128132353163520 2 7 6 10 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 158910904469025 0 1 4 6 7 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 186298639078945 0 1 5 4 3 2 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_6 G b6_9) b6_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 130294966669345 0 1 5 4 3 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 582659364385 0 1 5 4 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 92911575642145 0 1 3 10 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 574069434145 0 1 5 4 8 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
          · rcases e54 G with r7_10|b7_10
            · rcases e5 G with r0_7|b0_7
              · rcases e18 G with r1_10|b1_10
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 150634824353040 1 4 5 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 129766401441825 0 1 4 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 73669786601505 0 1 10 11 6 4 5 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_0 G r0_7))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 130041275154465 0 1 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 94560483244065 0 1 4 6 11 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
                            · rcases e15 G with r1_7|b1_7
                              · rcases e16 G with r1_8|b1_8
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 127979690852385 0 1 4 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 92374387064865 0 1 8 10 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                    · exact Or.inr (fast10 132354873006625 0 1 5 7 6 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 132229164800545 0 1 8 9 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 378837309985 0 1 7 6 9 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 76381802240545 0 1 5 11 10 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · rcases e28 G with r3_4|b3_4
                  · rcases e38 G with r4_8|b4_8
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 132167250542625 0 1 9 8 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 140740028351265 0 1 2 3 4 5 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_11 (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 131943917432865 0 1 3 4 5 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 130041275154465 0 1 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 74182680812065 0 1 10 11 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 74182781082145 0 1 10 11 5 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 74384544270625 0 1 10 11 5 4 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 74320119757345 0 1 10 11 5 4 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · rcases e34 G with r3_10|b3_10
                · rcases e38 G with r4_8|b4_8
                  · rcases e20 G with r2_4|b2_4
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 126880179298560 2 3 10 4 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) r4_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 113903690449680 1 4 2 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e22 G with r2_6|b2_6
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 131981744735265 0 1 4 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 164929009308705 0 1 4 2 3 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 6599344346145 0 1 4 2 3 10 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 129744670774305 0 1 4 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 148460800385280 2 3 7 5 4 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 3597193847040 2 3 10 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6))
                                          · exact Or.inr (fast10 76281206048545 0 1 5 11 10 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 150635073057825 0 1 3 2 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 115450130433825 0 1 4 6 7 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_0 G r0_10))
                                          · exact Or.inr (fast10 88624374756385 0 1 3 2 11 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_5 G b5_11) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 169687556043265 0 2 3 8 9 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 186230942758945 0 1 5 7 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 70740949891105 0 1 5 11 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 76381802240545 0 1 5 11 10 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 582659368225 0 1 5 4 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 574069434145 0 1 5 4 8 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 76418896652065 0 1 5 11 10 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 76417789372705 0 1 5 11 10 7 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
    · rcases e35 G with r3_11|b3_11
      · rcases e50 G with r6_10|b6_10
        · rcases e19 G with r1_11|b1_11
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 111052620797985 0 1 4 6 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 167569273259280 1 4 6 7 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e57 G with r8_11|b8_11
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 140777552573985 0 1 4 6 7 2 3 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_0 G r0_8))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e54 G with r7_10|b7_10
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 52778296165665 0 1 11 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 167127498769680 1 4 5 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 58293285822720 2 3 11 8 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_8 G r8_11) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 165507974234145 0 1 4 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 123734837060880 1 4 6 7 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                                  · exact Or.inr (fast10 186242674738465 0 1 8 3 2 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 111776527320865 0 1 5 4 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 6049045457185 0 1 5 4 10 7 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 111574663862305 0 1 5 4 10 11 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 111767937386785 0 1 5 4 10 11 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 57690007378465 0 1 11 10 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 6013058325025 0 1 5 4 10 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
      · rcases e24 G with r2_8|b2_8
        · rcases e5 G with r0_7|b0_7
          · rcases e16 G with r1_8|b1_8
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 92374387064865 0 1 8 10 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
              · exact Or.inr (fast10 76555803308545 0 2 3 11 10 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 148721838234145 0 1 8 9 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 111603269005345 0 1 5 4 10 11 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 111776527317025 0 1 5 4 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_467 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (b3_8 : G.blue 3 8) (b6_9 : G.blue 6 9) (r4_7 : G.red 4 7) (r1_4 : G.red 1 4) (r6_11 : G.red 6 11) (b0_9 : G.blue 0 9) (b2_7 : G.blue 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · rcases e25 G with r2_9|b2_9
    · exact Or.inl (fast9 113903942181120 2 3 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
    · rcases e34 G with r3_10|b3_10
      · rcases e38 G with r4_8|b4_8
        · rcases e10 G with r1_2|b1_2
          · rcases e17 G with r1_9|b1_9
            · exact Or.inl (fast9 113902616850960 1 2 3 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 148459990893345 0 1 2 3 4 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
              · rcases e35 G with r3_11|b3_11
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 131980151046945 0 1 2 3 4 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 148462255817505 0 1 2 3 4 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e50 G with r6_10|b6_10
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 131981744812560 1 2 3 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 111052939936545 0 1 2 3 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                            · exact Or.inr (fast10 564378879265 0 1 8 3 2 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 161991251861760 2 3 10 8 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                          · exact Or.inr (fast10 150929616693025 0 1 5 9 8 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                    · exact Or.inr (fast10 388530214945 0 1 5 4 9 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_0 G b0_8))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150635073061665 0 1 2 3 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 169601366263585 0 1 5 9 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e8 G with r0_10|b0_10
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 150858411343905 0 1 9 8 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 115450130433825 0 1 4 6 7 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_0 G r0_10))
                · rcases e43 G with r5_7|b5_7
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 113903693598720 3 4 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 115965463560225 0 1 4 5 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 148459990762785 0 1 4 3 2 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 150634826575905 0 1 3 4 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 150634978559265 0 1 4 3 2 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 111052980437025 0 1 4 3 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e54 G with r7_10|b7_10
                                      · rcases e58 G with r9_10|b9_10
                                        · exact Or.inl (fast9 130105448005665 0 1 4 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e15 G with r1_7|b1_7
                                          · exact Or.inl (fast9 148435030597665 0 1 7 5 4 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                          · rcases e2 G with r0_4|b0_4
                                            · rcases e20 G with r2_4|b2_4
                                              · exact Or.inl (fast9 129744670774305 0 1 4 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                              · exact Or.inr (fast10 130103158323745 0 1 3 8 9 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 148867871556385 0 1 2 3 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 113939196163105 0 1 3 2 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 149122716808225 0 1 3 2 7 6 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 167486551439905 0 1 3 8 9 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e47 G with r5_11|b5_11
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 131981497278720 2 3 4 5 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 97858519007265 0 1 4 5 11 6 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_0 G r0_10))
                                · rcases e20 G with r2_4|b2_4
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 150634795041825 0 1 4 2 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 9896734394145 0 1 6 7 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                                          · rcases e9 G with r0_11|b0_11
                                            · exact Or.inl (fast9 161630364517665 0 1 10 3 2 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_7 r7_11 (r11_0 G r0_11))
                                            · rcases e44 G with r5_8|b5_8
                                              · exact Or.inl (fast9 150652006367265 0 1 4 8 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_5 G r5_8) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                              · exact Or.inr (fast10 176284620589345 0 1 5 8 9 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))
                                      · exact Or.inr (fast10 74176668927265 0 1 10 11 2 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 371954321185 0 1 5 4 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 444970861345 0 1 2 4 5 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 70740698232865 0 1 5 11 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 111776527320865 0 1 5 4 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e9 G with r0_11|b0_11
                      · rcases e18 G with r1_10|b1_10
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 150635072931105 0 1 4 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 167569558536225 0 1 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e50 G with r6_10|b6_10
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 166026394428705 0 1 4 5 2 3 10 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_6 G r6_10) r6_11 (r11_0 G r0_11))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 165289786540065 0 1 4 8 9 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                  · rcases e48 G with r6_8|b6_8
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 158701306724385 0 1 4 3 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 158357709341985 0 1 4 3 2 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 97892627054625 0 1 4 5 11 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                                          · rcases e1 G with r0_3|b0_3
                                            · exact Or.inl (fast9 131960269934625 0 1 4 8 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 148847547427105 0 1 5 7 6 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 167633734339105 0 1 5 7 6 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                              · exact Or.inr (fast10 111777398425360 1 5 7 6 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
                        · exact Or.inr (fast10 169695032408080 1 5 7 6 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 176365402884385 0 1 5 7 6 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 76555803296545 0 1 2 11 10 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))
            · rcases e42 G with r5_6|b5_6
              · rcases e35 G with r3_11|b3_11
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 113903945252880 1 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 111069877182720 2 3 4 8 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e54 G with r7_10|b7_10
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 131981748936960 2 3 4 5 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 113903945256960 3 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 165507977318400 3 4 5 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_3 G r3_11))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 91278382014720 2 3 10 8 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4))
                                  · exact Or.inr (fast10 169841632740385 0 1 5 2 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169904614696225 0 1 5 4 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 11504475722785 0 1 5 2 3 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 169758590255905 0 1 2 3 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169768329970465 0 1 2 7 6 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e59 G with r9_11|b9_11
                · rcases e27 G with r2_11|b2_11
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 165507974242560 2 3 4 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11))
                    · exact Or.inr (fast10 11431465468705 0 1 2 3 8 9 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 169694228150305 0 1 5 6 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e11 G with r1_3|b1_3
                  · rcases e43 G with r5_7|b5_7
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 92360965435425 0 1 3 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                      · exact Or.inr (fast10 169904614565185 0 4 5 1 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169905688175905 0 1 5 7 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169875996685345 0 1 3 2 7 6 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) b5_9 b9_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 710971516705 0 1 5 4 8 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_0 G b0_9))
      · rcases e9 G with r0_11|b0_11
        · rcases e14 G with r1_6|b1_6
          · rcases e47 G with r5_11|b5_11
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 167155882808865 0 1 6 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e38 G with r4_8|b4_8
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 167568199667745 0 1 6 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 163854135263265 0 1 6 7 10 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 158555284242465 0 1 9 8 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 167569558536225 0 1 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 167568203907105 0 1 6 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 9141673564705 0 1 5 4 9 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 95283852900385 0 1 5 4 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 7324331702305 0 1 5 6 7 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 710971516705 0 1 5 4 8 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 76555798734625 0 1 5 11 10 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_0 G b0_9))
          · rcases e41 G with r4_11|b4_11
            · rcases e46 G with r5_10|b5_10
              · rcases e57 G with r8_11|b8_11
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 164050711805985 0 1 9 8 10 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 128197629972480 3 4 5 10 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 164344243617825 0 1 4 5 10 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_7 G r7_10) r7_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 113251996353825 0 1 4 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 165507974234145 0 1 4 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 94835464763425 0 1 5 9 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 113976671241505 0 1 6 7 2 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 163855271657505 0 1 4 5 10 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 9094428662305 0 1 5 9 8 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 149161043322145 0 1 6 7 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
              · rcases e6 G with r0_8|b0_8
                · rcases e59 G with r9_11|b9_11
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 165507974234145 0 1 4 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 4914888612385 0 1 5 10 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 74039232067600 1 5 10 11 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6))
                · exact Or.inr (fast10 5061487908385 0 1 5 10 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 95210838456865 0 1 5 4 11 10 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
        · exact Or.inr (fast10 186094040680225 0 1 5 9 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 509359708705 0 1 5 4 3 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))

theorem b910_468 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (b3_8 : G.blue 3 8) (b6_9 : G.blue 6 9) (r4_7 : G.red 4 7) (r1_4 : G.red 1 4) (b6_11 : G.blue 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · rcases e31 G with r3_7|b3_7
    · rcases e41 G with r4_11|b4_11
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 8350295466240 2 3 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 113903942172705 0 1 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e26 G with r2_10|b2_10
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 113251107182625 0 1 4 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
              · rcases e52 G with r7_8|b7_8
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 10120394645760 2 3 9 8 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10))
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 5052763890960 1 4 5 10 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 5538364749345 0 1 4 5 10 2 3 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 r7_8 (r8_0 G r0_8))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 115964989743360 2 3 7 6 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e20 G with r2_4|b2_4
                              · rcases e43 G with r5_7|b5_7
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 9931850069025 0 1 3 2 4 5 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 r7_8 r8_10 (r10_0 G r0_10))
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 150634441949985 0 1 2 3 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 150635022673185 0 1 6 4 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 150634711176225 0 1 4 2 3 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e54 G with r7_10|b7_10
                                          · rcases e39 G with r4_9|b4_9
                                            · exact Or.inl (fast9 10193568233505 0 1 4 9 8 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
                                            · exact Or.inr (fast10 70884196260385 0 1 6 11 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 76417789372705 0 1 5 11 10 7 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 106069673155105 0 1 5 7 6 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 97858149906465 0 1 4 5 11 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 6599541557025 0 1 6 4 5 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
                                    · exact Or.inr (fast10 582659368225 0 1 5 4 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 71094649653025 0 1 6 11 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e28 G with r3_4|b3_4
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 6599375799585 0 1 4 3 2 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_5 G r5_10) r5_7 (r7_6 G) (r6_0 G r0_6))
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 6895728533760 2 3 4 9 8 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_5 G r5_10) r5_7 (r7_6 G) (r6_2 G r2_6))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 167569495630080 2 3 4 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                                          · rcases e18 G with r1_10|b1_10
                                            · rcases e3 G with r0_5|b0_5
                                              · exact Or.inl (fast9 129744529212705 0 1 4 3 2 10 11 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_0 G r0_5))
                                              · rcases e21 G with r2_5|b2_5
                                                · rcases e5 G with r0_7|b0_7
                                                  · exact Or.inl (fast9 148436492174625 0 1 4 3 2 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                  · rcases e35 G with r3_11|b3_11
                                                    · exact Or.inl (fast9 150634790810640 1 4 5 2 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_1 G r1_10))
                                                    · exact Or.inr (fast10 141083924526625 0 1 5 4 9 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 169831734203425 0 1 5 2 3 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 74192959608865 0 1 10 11 6 7 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_0 G b0_8))
                                        · exact Or.inr (fast10 158699212797985 0 1 5 4 9 8 3 2 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 106069673155105 0 1 5 7 6 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 169805964662305 0 1 5 4 3 2 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_6 G b6_9) b6_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 169621280810785 0 1 5 9 8 3 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 111600551110945 0 1 5 4 10 11 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                · rcases e27 G with r2_11|b2_11
                  · rcases e18 G with r1_10|b1_10
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 8797511968545 0 1 4 6 7 3 2 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_0 G r0_5))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 5499861038625 0 1 4 5 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 167569021804800 2 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                            · exact Or.inr (fast10 380544251425 0 1 5 4 9 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 111091597484065 0 1 5 4 10 11 6 7 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_0 G b0_3))
                    · exact Or.inr (fast10 74386233133345 0 1 10 11 6 7 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 141035572341025 0 1 5 9 8 7 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
            · rcases e5 G with r0_7|b0_7
              · rcases e28 G with r3_4|b3_4
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 5723319140385 0 1 9 8 10 5 4 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_0 G r0_7))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 148805853069345 0 1 4 3 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 148462255686945 0 1 4 3 2 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e52 G with r7_8|b7_8
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 7733363688225 0 1 2 3 4 5 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 113252122182945 0 1 4 3 2 11 10 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_0 G r0_7))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 6006667149345 0 1 4 5 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 94571966533665 0 1 8 7 11 10 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 130445001901345 0 1 8 3 2 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 92949367005985 0 1 2 10 11 6 7 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                              · exact Or.inr (fast10 113938053240865 0 1 5 7 6 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 150931176950305 0 1 5 9 8 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                        · exact Or.inr (fast10 167422291109665 0 1 5 9 8 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                · exact Or.inr (fast10 149121418941985 0 1 5 4 3 2 10 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_0 G b0_9))
              · rcases e11 G with r1_3|b1_3
                · rcases e44 G with r5_8|b5_8
                  · rcases e20 G with r2_4|b2_4
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 113903875138320 1 3 2 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                      · exact Or.inr (fast10 148660243420705 0 1 9 8 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 582659368225 0 1 5 4 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 148454088136225 0 1 5 8 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 148797682365985 0 1 3 8 9 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 88476430408225 0 1 5 4 11 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · rcases e8 G with r0_10|b0_10
      · rcases e57 G with r8_11|b8_11
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 116029950984225 0 1 4 6 7 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_0 G r0_10))
          · exact Or.inr (fast10 111327820421665 0 1 5 9 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 105851737119265 0 1 5 9 8 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 169623159857185 0 1 5 9 8 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
  · exact Or.inr (fast10 92874476657185 0 1 5 10 11 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_469 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (b3_8 : G.blue 3 8) (b6_9 : G.blue 6 9) (r4_7 : G.red 4 7) (b1_4 : G.blue 1 4) (r5_10 : G.red 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · rcases e52 G with r7_8|b7_8
    · rcases e33 G with r3_9|b3_9
      · exact Or.inl (fast9 167350455640320 2 3 9 8 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
      · rcases e5 G with r0_7|b0_7
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 167277256638720 2 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
          · rcases e47 G with r5_11|b5_11
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 87963487122465 0 1 3 2 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 5723453325345 0 1 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 161646840848640 2 3 10 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 58293853028385 0 1 11 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 132310766950945 0 1 4 5 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e20 G with r2_4|b2_4
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 129783179780865 0 3 2 4 5 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_0 G r0_8))
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 129783179772705 0 1 2 4 5 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_0 G r0_8))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 131980593542145 0 7 3 2 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 129781619492865 0 7 6 4 5 10 11 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_0 G r0_8))
                                · exact Or.inr (fast10 57764743240225 0 1 11 10 3 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                        · exact Or.inr (fast10 57681419786785 0 1 11 10 3 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                      · exact Or.inr (fast10 93020410557025 0 2 3 10 11 1 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e34 G with r3_10|b3_10
              · rcases e51 G with r6_11|b6_11
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 5500115043105 0 1 2 3 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 146460800739105 0 1 9 8 10 3 2 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 97856644396065 0 1 3 2 11 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 162072742928640 2 3 10 5 4 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_2 G r2_11))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 126443942418465 0 1 10 5 4 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 r6_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 109506365244705 0 1 10 3 2 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e58 G with r9_10|b9_10
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 3597444513825 0 1 10 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e31 G with r3_7|b3_7
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 108851778569505 0 1 10 3 2 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                            · rcases e15 G with r1_7|b1_7
                                              · rcases e21 G with r2_5|b2_5
                                                · exact Or.inl (fast9 9896550941985 0 1 7 3 2 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_6 r6_10 (r10_0 G r0_10))
                                                · rcases e29 G with r3_5|b3_5
                                                  · exact Or.inl (fast9 150634021404705 0 1 7 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                                  · rcases e57 G with r8_11|b8_11
                                                    · exact Or.inl (fast9 116029346825505 0 1 7 3 2 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_0 G r0_10))
                                                    · rcases e40 G with r4_10|b4_10
                                                      · rcases e26 G with r2_10|b2_10
                                                        · rcases e43 G with r5_7|b5_7
                                                          · rcases e28 G with r3_4|b3_4
                                                            · exact Or.inl (fast9 150633902860065 0 1 7 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                                            · rcases e23 G with r2_7|b2_7
                                                              · rcases e59 G with r9_11|b9_11
                                                                · exact Or.inl (fast9 115964922316065 0 1 7 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                                                · rcases e2 G with r0_4|b0_4
                                                                  · exact Or.inl (fast9 129743312213025 0 1 7 2 3 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                                                                  · rcases e30 G with r3_6|b3_6
                                                                    · exact Or.inl (fast9 9896519488545 0 1 7 2 3 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                                    · exact Or.inr (fast10 141179963982625 0 1 2 3 6 9 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                              · exact Or.inr (fast10 443550368545 0 1 2 7 6 9 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) (b5_0 G b0_5))
                                                          · exact Or.inr (fast10 516843346465 0 1 4 5 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                                        · exact Or.inr (fast10 92947394044705 0 1 2 10 11 5 4 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 149159924876065 0 1 2 3 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 378837309985 0 1 7 6 9 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 436061051425 0 1 4 5 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 95073400494625 0 1 4 5 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 95107877677345 0 1 4 5 11 10 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 74182680812065 0 1 10 11 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 169685576790625 0 2 3 8 9 1 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 95178492938785 0 1 4 5 11 10 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_0 G b0_2))
                · exact Or.inr (fast10 88476431391265 0 1 4 5 11 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_6 G b6_11) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 95210839439905 0 1 4 5 11 10 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
        · rcases e34 G with r3_10|b3_10
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 161646840848640 2 3 10 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11))
            · rcases e22 G with r2_6|b2_6
              · rcases e58 G with r9_10|b9_10
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 57546002407680 2 3 11 10 9 8 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) r4_6 (r6_2 G r2_6))
                  · exact Or.inr (fast10 88543590572065 0 1 4 5 11 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 95073400494625 0 1 4 5 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 372206958625 0 1 4 5 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e51 G with r6_11|b6_11
            · rcases e19 G with r1_11|b1_11
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 167277256638720 2 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
                · rcases e44 G with r5_8|b5_8
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 61126048284705 0 1 11 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e41 G with r4_11|b4_11
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 158481730832400 1 9 8 5 4 7 6 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) r2_11 (r11_1 G r1_11))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 129766149792000 2 3 4 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 165507409117440 2 6 7 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11))
                              · exact Or.inr (fast10 130294966669345 0 1 5 4 3 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 76418893702945 0 1 4 11 10 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 372206958625 0 1 4 5 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 574070417185 0 1 4 5 8 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 163855020007680 2 3 4 5 10 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_2 G r2_11))
                · exact Or.inr (fast10 57727203561505 0 1 11 10 3 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 148780506898465 0 1 4 5 9 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_3 G b3_9) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 379941263905 0 1 4 5 9 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · rcases e4 G with r0_6|b0_6
    · rcases e15 G with r1_7|b1_7
      · rcases e34 G with r3_10|b3_10
        · rcases e52 G with r7_8|b7_8
          · rcases e17 G with r1_9|b1_9
            · exact Or.inl (fast9 5723201667105 0 1 9 8 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e8 G with r0_10|b0_10
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 3953354154240 2 3 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 5499863384865 0 1 2 3 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 111068818440225 0 1 7 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 6958811185185 0 1 7 8 9 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · exact Or.inr (fast10 95073400494625 0 1 4 5 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 169694162286625 0 1 4 5 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 379941263905 0 1 4 5 9 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 167495139031585 0 1 4 5 9 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
      · rcases e34 G with r3_10|b3_10
        · rcases e47 G with r5_11|b5_11
          · rcases e38 G with r4_8|b4_8
            · rcases e8 G with r0_10|b0_10
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 123370945708065 0 1 9 8 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 5499863384865 0 1 2 3 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 10330235504385 0 6 7 4 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 4421827571745 0 1 3 10 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 129757560963105 0 1 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 113903912812545 0 6 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e54 G with r7_10|b7_10
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 10403254206465 0 6 7 5 4 8 9 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_0 G r0_10))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 80845013909505 0 6 7 11 5 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                    · rcases e6 G with r0_8|b0_8
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 75905803771905 0 6 7 11 10 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                                        · exact Or.inr (fast10 167632577976865 0 1 4 5 3 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 130128923564065 0 1 4 5 9 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 167488524401185 0 1 3 8 9 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                          · exact Or.inr (fast10 167486551439905 0 1 3 8 9 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                    · exact Or.inr (fast10 516843346465 0 1 4 5 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 169694162286625 0 1 4 5 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 378836326945 0 1 7 6 9 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 70951403414800 1 4 5 11 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
        · exact Or.inr (fast10 167495139031585 0 1 4 5 9 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
    · rcases e54 G with r7_10|b7_10
      · rcases e15 G with r1_7|b1_7
        · rcases e47 G with r5_11|b5_11
          · rcases e8 G with r0_10|b0_10
            · rcases e23 G with r2_7|b2_7
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 5723453333760 2 3 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                · rcases e51 G with r6_11|b6_11
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 150634442929185 0 1 3 2 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 150857781215265 0 1 9 8 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 113903343501345 0 1 7 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 113903125397760 2 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 150994683297825 0 1 7 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 115964927803425 0 1 7 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 150634258367265 0 1 2 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e43 G with r5_7|b5_7
                                        · rcases e1 G with r0_3|b0_3
                                          · exact Or.inl (fast9 131942305861665 0 1 7 5 4 6 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                          · rcases e50 G with r6_10|b6_10
                                            · rcases e38 G with r4_8|b4_8
                                              · exact Or.inl (fast9 97891773775905 0 1 7 6 11 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_8 r8_10 (r10_0 G r0_10))
                                              · rcases e53 G with r7_9|b7_9
                                                · rcases e24 G with r2_8|b2_8
                                                  · exact Or.inl (fast9 108892576293120 2 3 10 4 5 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_2 G r2_8))
                                                  · rcases e31 G with r3_7|b3_7
                                                    · rcases e58 G with r9_10|b9_10
                                                      · rcases e16 G with r1_8|b1_8
                                                        · exact Or.inl (fast9 150647174725665 0 1 8 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                                        · rcases e6 G with r0_8|b0_8
                                                          · exact Or.inl (fast9 113838918991905 0 1 7 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                          · rcases e26 G with r2_10|b2_10
                                                            · rcases e44 G with r5_8|b5_8
                                                              · exact Or.inl (fast9 10476304269345 0 1 7 6 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                              · rcases e18 G with r1_10|b1_10
                                                                · rcases e5 G with r0_7|b0_7
                                                                  · rcases e3 G with r0_5|b0_5
                                                                    · exact Or.inl (fast9 6598002496545 0 1 7 2 3 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                                                    · rcases e2 G with r0_4|b0_4
                                                                      · exact Or.inl (fast9 129743186383905 0 1 7 2 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                                                      · rcases e30 G with r3_6|b3_6
                                                                        · exact Or.inl (fast9 9896519488545 0 1 7 2 3 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                                        · exact Or.inr (fast10 123579266209825 0 1 4 5 8 9 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_0 G b0_6))
                                                                  · exact Or.inr (fast10 574073750305 0 1 2 3 8 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                                                · exact Or.inr (fast10 74384548586785 0 1 10 11 2 3 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_0 G b0_9))
                                                            · exact Or.inr (fast10 111574669407265 0 1 3 2 10 11 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_8 (b8_0 G b0_8))
                                                      · exact Or.inr (fast10 151341766043425 0 1 5 4 8 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                                    · exact Or.inr (fast10 371955304225 0 1 4 5 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 573822092065 0 1 2 3 8 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 150976862578465 0 1 4 5 9 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 436384252705 0 1 2 3 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 167495139031585 0 1 4 5 9 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                          · exact Or.inr (fast10 95176651912225 0 1 3 2 11 10 4 5 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_0 G b0_6))
                      · exact Or.inr (fast10 379941263905 0 1 4 5 9 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 158699213781025 0 1 4 5 9 8 3 2 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_0 G b0_6))
              · exact Or.inr (fast10 371955300385 0 1 4 5 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 169694162286625 0 1 4 5 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 88613937444385 0 1 4 5 11 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
        · exact Or.inr (fast10 363367707265 0 2 3 8 9 5 4 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4) b1_7 (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 167471348910625 0 1 4 5 9 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))

theorem b910_470 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (_r7_11 : G.red 7 11) (b1_5 : G.blue 1 5) (b3_8 : G.blue 3 8) (b6_9 : G.blue 6 9) (r4_7 : G.red 4 7) (b1_4 : G.blue 1 4) (b5_10 : G.blue 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · rcases e54 G with r7_10|b7_10
    · rcases e59 G with r9_11|b9_11
      · rcases e35 G with r3_11|b3_11
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 59671869661440 2 3 11 9 8 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
          · rcases e5 G with r0_7|b0_7
            · rcases e50 G with r6_10|b6_10
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 97201820812065 0 1 2 3 11 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 165507976335360 3 5 4 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_3 G r3_11))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 53075467772160 2 3 11 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 105554048996385 0 1 7 2 3 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 57610946945280 2 3 11 10 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7))
                            · rcases e9 G with r0_11|b0_11
                              · rcases e19 G with r1_11|b1_11
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 167568954381345 0 1 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 163162317948705 0 1 7 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 146742725087265 0 1 7 6 10 8 9 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                      · rcases e43 G with r5_7|b5_7
                                        · rcases e41 G with r4_11|b4_11
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 113903338017825 0 1 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                            · rcases e17 G with r1_9|b1_9
                                              · exact Or.inl (fast9 5723421868065 0 1 9 8 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                              · rcases e40 G with r4_10|b4_10
                                                · exact Or.inl (fast9 165507374579745 0 1 7 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                                · rcases e57 G with r8_11|b8_11
                                                  · rcases e27 G with r2_11|b2_11
                                                    · rcases e11 G with r1_3|b1_3
                                                      · exact Or.inl (fast9 167127227446305 0 1 3 2 7 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_4 G r4_7) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                                      · rcases e47 G with r5_11|b5_11
                                                        · rcases e28 G with r3_4|b3_4
                                                          · exact Or.inl (fast9 167126690583585 0 1 7 2 3 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                                          · rcases e52 G with r7_8|b7_8
                                                            · rcases e16 G with r1_8|b1_8
                                                              · exact Or.inl (fast9 167139849142305 0 1 8 7 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                                              · rcases e31 G with r3_7|b3_7
                                                                · rcases e53 G with r7_9|b7_9
                                                                  · rcases e2 G with r0_4|b0_4
                                                                    · exact Or.inl (fast9 113250637796385 0 1 7 2 3 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                                                                    · rcases e20 G with r2_4|b2_4
                                                                      · exact Or.inl (fast9 167126690579745 0 1 7 3 2 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                                                      · rcases e6 G with r0_8|b0_8
                                                                        · exact Or.inl (fast9 130331672051745 0 1 7 4 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                                                        · rcases e24 G with r2_8|b2_8
                                                                          · exact Or.inl (fast9 163853874792225 0 1 7 6 10 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                                          · rcases e8 G with r0_10|b0_10
                                                                            · exact Or.inl (fast9 115964922319905 0 1 7 2 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                                                            · rcases e14 G with r1_6|b1_6
                                                                              · exact Or.inl (fast9 158331340883745 0 1 6 4 5 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                                              · exact Or.inr (fast10 11291529344545 0 1 6 9 8 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                                                                  · rcases e4 G with r0_6|b0_6
                                                                    · exact Or.inl (fast9 105554080453665 0 1 7 2 3 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                                                                    · exact Or.inr (fast10 582410912545 0 1 2 3 4 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                                                · exact Or.inr (fast10 436061051425 0 1 4 5 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                                            · exact Or.inr (fast10 719564653345 0 1 2 3 4 5 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_0 G b0_9))
                                                        · exact Or.inr (fast10 167559570080545 0 1 2 3 8 9 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                    · exact Or.inr (fast10 76592159556385 0 1 2 11 10 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 149159924876065 0 1 2 3 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 151066895663905 0 1 2 3 8 9 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 516843346465 0 1 4 5 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 57690006395425 0 1 11 10 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 186251265655585 0 1 2 3 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e2 G with r0_4|b0_4
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 59672246157345 0 1 11 9 8 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                            · exact Or.inr (fast10 186114413455120 1 7 6 9 8 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_1 G b1_11))
                          · exact Or.inr (fast10 370249725985 0 1 7 6 9 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 509360691745 0 1 4 5 3 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · exact Or.inr (fast10 6013059308065 0 1 4 5 10 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 582660351265 0 1 4 5 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
        · rcases e15 G with r1_7|b1_7
          · rcases e4 G with r0_6|b0_6
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 141245256302625 0 1 7 4 5 8 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_0 G r0_6))
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 148804393500705 0 1 7 4 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                · exact Or.inr (fast10 148730429020705 0 1 4 9 8 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 111703681626145 0 1 4 5 10 11 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
          · exact Or.inr (fast10 148778545879585 0 1 7 6 9 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_5 G b5_9) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 111566074911265 0 1 4 5 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 4914888612385 0 1 5 10 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 92874476657185 0 1 5 10 11 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_471 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (r3_10 : G.red 3 10) (r0_11 : G.red 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e23 G with r2_7|b2_7
  · exact Or.inl (fast9 167127176934945 0 1 4 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
  · rcases e33 G with r3_9|b3_9
    · exact Or.inl (fast9 167559626453025 0 1 4 6 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e18 G with r1_10|b1_10
      · rcases e25 G with r2_9|b2_9
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 3743466669345 0 1 10 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
          · rcases e40 G with r4_10|b4_10
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 167157279424545 0 1 4 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 3743466800400 1 4 10 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                · rcases e41 G with r4_11|b4_11
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 76373108693025 0 1 4 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 10412124952080 1 4 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 167486595036705 0 1 6 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 167486544901665 0 1 4 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 580950333985 0 1 6 7 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 166314019153185 0 1 8 9 2 3 10 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_4 G r4_10) r4_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 130032287656225 0 1 8 9 5 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 167486595036705 0 1 6 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 88511817882145 0 1 6 7 11 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 162070725149985 0 1 10 3 2 9 8 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_0 G r0_11))
              · exact Or.inr (fast10 148711788655105 0 2 3 9 5 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 167157279424545 0 1 4 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e14 G with r1_6|b1_6
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 167125823288865 0 1 6 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e16 G with r1_8|b1_8
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 167138726080545 0 1 8 6 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 167138719790625 0 1 8 6 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 167569558536225 0 1 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 167144642015265 0 1 4 8 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 167143031404065 0 1 4 8 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e13 G with r1_5|b1_5
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 167147309594145 0 1 4 6 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 167632660856865 0 1 5 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e32 G with r3_8|b3_8
                                    · exact Or.inl (fast9 167151624548385 0 1 5 4 6 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 148870448431360 2 4 5 3 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                              · rcases e58 G with r9_10|b9_10
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 165442196078625 0 1 6 4 5 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 5942494298145 0 1 4 5 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 158847758263585 0 1 5 4 2 3 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_0 G b0_7))
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 167633983045665 0 1 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 92940411116065 0 1 5 10 11 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 167156426014785 0 7 6 1 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 130105299999265 0 1 5 8 9 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 167609491547425 0 1 5 4 2 3 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 132604434076705 0 1 5 2 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 167349197340705 0 1 9 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e26 G with r2_10|b2_10
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 167422221053985 0 1 4 9 8 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 111566225866785 0 1 4 5 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                      · rcases e15 G with r1_7|b1_7
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 5532073289505 0 1 4 5 10 3 2 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_0 G r0_6))
                                          · rcases e8 G with r0_10|b0_10
                                            · rcases e7 G with r0_9|b0_9
                                              · exact Or.inl (fast9 6150515023905 0 1 4 5 10 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e35 G with r3_11|b3_11
                                                · exact Or.inl (fast9 164926800037665 0 1 6 4 5 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                · exact Or.inr (fast10 140962712361505 0 1 9 8 4 5 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 169533104342305 0 1 9 3 2 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 70738925558305 0 1 7 11 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 225930737185 0 1 9 8 4 2 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 150858316974625 0 1 9 8 4 5 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                              · exact Or.inr (fast10 225895086625 0 1 9 8 4 5 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 167349189637665 0 1 9 8 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 148659830589985 0 1 9 8 4 5 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_0 G b0_2))
                            · exact Or.inr (fast10 148659998368000 2 3 9 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                · rcases e46 G with r5_10|b5_10
                  · rcases e41 G with r4_11|b4_11
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 167569558536225 0 1 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 6150515023905 0 1 4 5 10 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 167155899520545 0 1 4 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 167422221053985 0 1 4 9 8 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 164926802380065 0 1 6 3 2 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 150922741484065 0 1 8 9 4 5 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 165223155105825 0 1 6 9 8 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 702385902625 0 1 8 2 3 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 167633731387425 0 1 4 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 111340450519585 0 1 8 9 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 289752504865 0 1 8 9 3 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 5500112693025 0 1 4 5 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 123435369237025 0 1 8 9 5 4 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · exact Or.inr (fast10 158620129449505 0 1 8 9 3 2 5 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_0 G b0_7))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e39 G with r4_9|b4_9
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 7176941294625 0 1 6 2 3 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                        · exact Or.inr (fast10 132230778848545 0 1 8 9 2 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 148724255099425 0 1 8 9 4 5 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_0 G b0_2))
                    · exact Or.inr (fast10 130032438610465 0 1 8 9 5 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
            · rcases e46 G with r5_10|b5_10
              · rcases e38 G with r4_8|b4_8
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 162208135053345 0 1 10 5 4 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 167148115095585 0 1 7 6 8 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 5530177462305 0 1 4 5 10 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 167157275246625 0 1 4 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 167147309590305 0 1 4 6 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 166060622168865 0 1 2 3 4 5 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 167155933070625 0 1 4 3 2 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e37 G with r4_7|b4_7
                                          · exact Or.inl (fast9 167152695078945 0 1 4 7 6 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                                          · exact Or.inr (fast10 151115260037665 0 1 6 7 4 5 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 151076598733345 0 1 6 7 3 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 149053679621665 0 1 6 7 3 2 10 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_0 G b0_5))
                            · exact Or.inr (fast10 149053674752545 0 1 6 7 5 4 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_0 G b0_2))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 94590619287585 0 1 4 5 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 161655145562145 0 1 10 7 6 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 111567194593825 0 1 6 7 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 149053674752545 0 1 6 7 5 4 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_0 G b0_2))
                          · exact Or.inr (fast10 106069641697825 0 1 6 7 5 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 88374379059745 0 1 6 7 11 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 580950333985 0 1 6 7 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 95108887255585 0 1 6 7 11 10 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · rcases e42 G with r5_6|b5_6
        · rcases e37 G with r4_7|b4_7
          · rcases e2 G with r0_4|b0_4
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 167125855729185 0 1 4 5 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 167147309594145 0 1 4 6 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e3 G with r0_5|b0_5
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 5523455361825 0 1 2 3 10 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 167486595167745 0 4 6 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 111274156818465 0 1 9 8 10 11 4 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_5 G r5_6) (r5_0 G r0_5))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 8349504725025 0 1 4 5 6 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 167155920494625 0 1 4 5 6 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 74394571409185 0 1 10 11 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 74257132452385 0 1 10 11 7 6 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 167156743667745 0 1 7 4 5 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 169737702626320 1 7 6 2 3 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 74287207712545 0 1 10 11 7 6 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_0 G b0_5))
            · exact Or.inr (fast10 74218387174945 0 1 10 11 7 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 74218384824865 0 1 10 11 7 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 74218485094945 0 1 10 11 7 6 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_472 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (r3_10 : G.red 3 10) (b0_11 : G.blue 0 11) (r2_5 : G.red 2 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · exact Or.inl (fast9 8349420840225 0 1 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
  · rcases e15 G with r1_7|b1_7
    · exact Or.inl (fast9 6629687972880 1 4 5 2 3 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
    · rcases e32 G with r3_8|b3_8
      · rcases e5 G with r0_7|b0_7
        · exact Or.inl (fast9 32619324705 0 1 4 5 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
        · rcases e30 G with r3_6|b3_6
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 167155936154640 1 4 5 2 3 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 9930086245665 0 1 4 5 2 3 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 r6_8 r8_10 (r10_0 G r0_10))
              · rcases e40 G with r4_10|b4_10
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 8067082625280 2 3 6 7 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 113610535215360 2 3 6 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 7731096544545 0 1 4 5 2 3 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 654566380560 1 4 5 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                            · rcases e35 G with r3_11|b3_11
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 40672388385 0 1 4 5 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 113902602113280 2 5 4 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 57198069162240 2 3 11 10 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 167157277344000 2 5 4 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_2 G r2_11))
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 113284211692560 1 4 5 2 3 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_1 G r1_6))
                                          · exact Or.inr (fast10 169806957709345 0 1 6 7 4 5 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_2 G b2_9) b2_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169875357329185 0 1 7 4 5 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 129764729299200 2 3 7 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                                  · rcases e16 G with r1_8|b1_8
                                    · rcases e52 G with r7_8|b7_8
                                      · rcases e42 G with r5_6|b5_6
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 131980120446480 1 4 5 6 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                                          · rcases e51 G with r6_11|b6_11
                                            · exact Or.inl (fast9 131981493027600 1 4 2 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 589823108880 1 4 5 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                                              · rcases e50 G with r6_10|b6_10
                                                · exact Or.inl (fast9 8836479079440 1 4 5 2 3 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_1 G r1_8))
                                                · exact Or.inr (fast10 111670030961185 0 1 7 6 10 11 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 140944811203105 0 1 9 7 6 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 141099077704225 0 1 7 8 9 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 169759429099585 0 6 7 1 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169600479561505 0 1 7 9 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e41 G with r4_11|b4_11
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 75894346686720 2 3 4 11 10 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5))
                                · rcases e16 G with r1_8|b1_8
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 75892081784865 0 1 4 11 10 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_0 G r0_5))
                                    · rcases e50 G with r6_10|b6_10
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 5510517921825 0 1 8 6 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 57763099207440 1 4 11 10 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                                          · rcases e38 G with r4_8|b4_8
                                            · rcases e57 G with r8_11|b8_11
                                              · exact Or.inl (fast9 148472828417040 1 4 5 2 3 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_1 G r1_8))
                                              · rcases e2 G with r0_4|b0_4
                                                · exact Or.inl (fast9 5510519154465 0 1 8 6 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 53139492992545 0 1 11 8 9 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 53293039048225 0 1 11 7 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 76519257104640 2 5 4 11 10 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) r3_6 r6_8 (r8_9 G) (r9_2 G r2_9))
                                        · exact Or.inr (fast10 57794784950305 0 1 11 10 6 7 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_0 G b0_5))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 167422223151360 2 5 4 9 8 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_2 G r2_11))
                                      · exact Or.inr (fast10 169768015691905 0 6 7 5 4 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8) b1_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169614169372705 0 1 8 9 5 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e25 G with r2_9|b2_9
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 5052863566080 2 5 4 10 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_3 G r3_10) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
                                  · exact Or.inr (fast10 53221092792865 0 1 11 4 5 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 169737920726305 0 1 7 3 2 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169875359548705 0 1 7 3 2 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 113263750160640 2 3 8 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                          · exact Or.inr (fast10 53211431475745 0 1 11 7 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 88374127401505 0 1 7 6 11 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · rcases e52 G with r7_8|b7_8
                  · rcases e33 G with r3_9|b3_9
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 32367666465 0 1 4 5 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 95146413814800 1 4 5 2 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_1 G r1_8))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 453239788560 1 4 5 2 3 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_1 G r1_8))
                            · exact Or.inr (fast10 167470243973665 0 1 7 6 9 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                        · exact Or.inr (fast10 148724421885985 0 1 8 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 76416871209505 0 1 7 11 10 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 167568218476800 2 5 4 6 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                      · exact Or.inr (fast10 76416871209505 0 1 7 11 10 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 167487356733985 0 1 7 8 9 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · rcases e41 G with r4_11|b4_11
            · rcases e58 G with r9_10|b9_10
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 111340987818240 2 3 8 9 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_2 G r2_7))
                · rcases e16 G with r1_8|b1_8
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 7731096544545 0 1 4 5 2 3 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 113838980931840 2 3 7 6 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 4756266819840 2 3 8 10 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 9302903592225 0 1 4 5 2 8 9 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_0 G r0_3))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 167632576861200 1 4 5 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_1 G r1_11))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 6637741036560 1 4 5 2 3 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_1 G r1_8))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 4767423363105 0 1 4 10 9 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_0 G r0_5))
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 5787595710720 2 3 8 9 10 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5))
                                        · rcases e57 G with r8_11|b8_11
                                          · rcases e25 G with r2_9|b2_9
                                            · rcases e8 G with r0_10|b0_10
                                              · exact Or.inl (fast9 10475429651745 0 1 4 5 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                              · rcases e47 G with r5_11|b5_11
                                                · exact Or.inl (fast9 76454716139280 1 4 5 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                                                · rcases e52 G with r7_8|b7_8
                                                  · exact Or.inl (fast9 132573913555200 2 3 8 7 6 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                                                  · exact Or.inr (fast10 53147942820385 0 1 11 5 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 57794533292065 0 1 11 10 7 6 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 53139354982945 0 1 11 8 9 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 53464920516385 0 1 11 7 6 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 57657795127585 0 1 11 10 4 5 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e18 G with r1_10|b1_10
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 5785329952545 0 1 8 9 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 580703114785 0 1 7 6 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 74394571405345 0 1 10 11 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 186252069962785 0 1 7 2 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 3596877308160 2 3 10 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                    · exact Or.inr (fast10 289781750305 0 1 8 9 5 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · rcases e16 G with r1_8|b1_8
                · rcases e37 G with r4_7|b4_7
                  · rcases e24 G with r2_8|b2_8
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 7731096544545 0 1 4 5 2 3 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 9922532312865 0 1 4 7 6 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_0 G r0_10))
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 131954285909025 0 1 8 2 5 4 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 26937096225 0 1 4 7 6 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_0 G r0_5))
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 167152697176320 2 5 4 7 6 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_2 G r2_11))
                                · exact Or.inr (fast10 132560753546785 0 1 7 6 3 2 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_0 G b0_5))
                            · exact Or.inr (fast10 11614472853025 0 1 7 6 3 2 4 5 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 b9_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 186398158116385 0 1 7 6 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186368637940225 0 2 3 6 7 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 111340450519585 0 1 8 9 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · rcases e54 G with r7_10|b7_10
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 6637741036560 1 4 5 2 3 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_1 G r1_8))
                · rcases e27 G with r2_11|b2_11
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 5787058970880 2 3 8 9 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                    · exact Or.inr (fast10 111340450519585 0 1 8 9 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 123833379477025 0 1 7 6 3 2 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 130430986105345 0 2 3 6 7 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
      · rcases e41 G with r4_11|b4_11
        · rcases e22 G with r2_6|b2_6
          · rcases e46 G with r5_10|b5_10
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 5500112693025 0 1 4 5 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 5051002279440 1 4 5 10 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e42 G with r5_6|b5_6
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 132164827357440 2 3 9 8 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 5523449813025 0 1 4 5 10 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 3815697096960 2 3 10 5 4 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 3953102496000 2 3 10 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 109367202750720 2 3 10 5 4 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 8834836035105 0 1 4 5 6 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                  · rcases e14 G with r1_6|b1_6
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 8797260314145 0 1 4 7 6 2 3 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 7177044644880 1 4 5 2 3 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_1 G r1_6))
                                        · rcases e20 G with r2_4|b2_4
                                          · rcases e47 G with r5_11|b5_11
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 148461006823680 2 3 4 7 6 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                                              · rcases e8 G with r0_10|b0_10
                                                · exact Or.inl (fast9 150634258171425 0 1 4 7 6 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_2 G r2_6) r2_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                                                · exact Or.inr (fast10 169739377979905 0 2 3 4 5 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                            · rcases e2 G with r0_4|b0_4
                                              · exact Or.inl (fast9 148434124891425 0 1 6 5 2 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                              · exact Or.inr (fast10 141100255425025 0 2 3 8 9 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 387426261025 0 1 7 6 9 5 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_0 G b0_8))
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 3596877308160 2 3 10 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                                      · exact Or.inr (fast10 95083110111265 0 1 6 7 11 10 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 76416871213345 0 1 7 11 10 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 8834836035105 0 1 4 5 6 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e14 G with r1_6|b1_6
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 115448775804705 0 1 6 5 4 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 169687722177025 0 2 3 8 9 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 516526807585 0 1 6 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 176365052922145 0 1 7 4 5 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e27 G with r2_11|b2_11
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 9239356842240 2 3 7 6 4 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_2 G r2_5))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 3806508622080 2 3 10 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                          · exact Or.inr (fast10 186180513575425 0 2 3 8 9 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 176365119768865 0 1 7 6 5 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 516274166305 0 1 7 6 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 76382510029345 0 1 7 11 10 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · rcases e58 G with r9_10|b9_10
            · rcases e18 G with r1_10|b1_10
              · rcases e2 G with r0_4|b0_4
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 3317418231585 0 1 10 8 6 7 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) (r4_0 G r0_4))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 76311234281505 0 1 4 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 9931695739920 1 4 5 2 3 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_1 G r1_10))
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 76308821901345 0 1 5 11 10 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                          · exact Or.inr (fast10 176220766496545 0 1 5 9 8 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 176502562907425 0 1 7 6 2 3 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 580703118625 0 1 7 6 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 74394571409185 0 1 10 11 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 186398158120225 0 1 7 6 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 70884952218145 0 1 7 11 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_473 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (r3_10 : G.red 3 10) (_b0_11 : G.blue 0 11) (b2_5 : G.blue 2 5) (r1_8 : G.red 1 8) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · rcases e1 G with r0_3|b0_3
    · exact Or.inl (fast9 131954353999905 0 1 8 6 4 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
    · rcases e5 G with r0_7|b0_7
      · exact Or.inl (fast9 94560420329505 0 1 4 5 11 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 76454716139280 1 4 5 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 75868604098320 1 4 5 11 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_1 G r1_6))
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 148473848685840 1 4 6 7 2 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_1 G r1_8))
            · exact Or.inr (fast10 88468868868385 0 1 6 7 11 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
  · rcases e17 G with r1_9|b1_9
    · exact Or.inl (fast9 8350540653840 1 4 6 7 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
    · rcases e40 G with r4_10|b4_10
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 4421501294625 0 1 4 10 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 3888673604880 1 4 10 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 4438717781520 1 4 5 10 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_1 G r1_8))
            · exact Or.inr (fast10 113457273809185 0 1 9 6 7 11 10 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
      · rcases e49 G with r6_9|b6_9
        · rcases e31 G with r3_7|b3_7
          · rcases e22 G with r2_6|b2_6
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 57763132757520 1 4 11 10 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_1 G r1_8))
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 4986577770000 1 4 5 10 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_1 G r1_8))
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 590141867280 1 4 5 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 167140061771280 1 4 8 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 5517036709665 0 1 4 8 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 r8_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 8836157240865 0 1 4 6 7 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                          · exact Or.inr (fast10 130403801576065 0 2 3 5 4 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11) b1_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 129965719132705 0 1 9 8 4 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 129950833510945 0 1 9 5 4 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
          · exact Or.inr (fast10 129950682552865 0 1 9 5 4 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 113457275341345 0 1 9 6 7 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))

theorem b910_474 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (r3_10 : G.red 3 10) (b0_11 : G.blue 0 11) (b2_5 : G.blue 2 5) (r1_8 : G.red 1 8) (b2_7 : G.blue 2 7) (r4_10 : G.red 4 10) (r0_3 : G.red 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · exact Or.inl (fast9 129763914258465 0 1 4 6 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
  · rcases e53 G with r7_9|b7_9
    · exact Or.inl (fast9 9239884173345 0 1 4 6 7 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
    · rcases e43 G with r5_7|b5_7
      · exact Or.inl (fast9 8827605061665 0 1 4 5 7 6 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
      · rcases e50 G with r6_10|b6_10
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 6004431624225 0 1 4 6 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
          · rcases e28 G with r3_4|b3_4
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 132375254372385 0 1 4 6 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 131954353999905 0 1 8 6 4 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                · rcases e39 G with r4_9|b4_9
                  · rcases e14 G with r1_6|b1_6
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 7993035036705 0 1 4 9 8 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 9239347433505 0 1 7 6 4 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 9238529544225 0 1 6 5 4 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 131967221010465 0 1 6 4 5 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                              · exact Or.inr (fast10 151076352297505 0 1 7 6 5 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                            · exact Or.inr (fast10 186325148895265 0 1 7 6 5 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e32 G with r3_8|b3_8
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 5530177462305 0 1 4 5 10 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 7993035036705 0 1 4 9 8 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 5533902016545 0 1 4 5 10 6 7 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_3 G r3_8) (r3_0 G r0_3))
                              · exact Or.inr (fast10 186252388206625 0 1 6 7 8 9 5 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 176502814565665 0 1 6 7 2 3 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_0 G b0_11))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 9094174052385 0 1 4 9 8 7 6 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_3 G r3_10) (r3_0 G r0_3))
                          · exact Or.inr (fast10 186252389254945 0 1 6 7 8 9 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186325403698465 0 1 6 7 2 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e52 G with r7_8|b7_8
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 8827856719905 0 1 4 5 6 7 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 9020874657825 0 1 9 8 7 6 4 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_3 G r3_10) (r3_0 G r0_3))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 7723760719905 0 1 4 6 7 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                            · exact Or.inr (fast10 186025608742945 0 1 9 4 5 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e13 G with r1_5|b1_5
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 5523448829985 0 1 5 4 10 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                          · rcases e10 G with r1_2|b1_2
                            · rcases e46 G with r5_10|b5_10
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 8349423059745 0 1 2 3 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 6077483814945 0 1 4 5 10 6 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 6619424919585 0 1 7 6 8 10 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 176403779183905 0 1 7 6 2 3 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 74356462519585 0 1 10 11 2 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 186252389712385 0 2 6 7 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 176430085833505 0 1 2 6 7 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e26 G with r2_10|b2_10
                            · rcases e51 G with r6_11|b6_11
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 7718161324065 0 1 4 5 8 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) r6_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                · rcases e31 G with r3_7|b3_7
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 7697715451425 0 1 6 7 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 8130440435745 0 1 4 6 8 9 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 7722439514145 0 1 4 5 6 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_8 r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 167633985997345 0 1 5 6 7 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 176293110122785 0 1 5 4 9 8 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 158701058263585 0 1 5 4 9 8 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_2 G b2_11) (b2_0 G b0_2))
                            · exact Or.inr (fast10 186188714739745 0 1 5 4 9 8 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 176576678351905 0 1 5 2 3 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 5940007114785 0 1 4 6 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 186368351733025 0 1 6 7 2 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 176429800621345 0 1 6 7 2 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
            · rcases e17 G with r1_9|b1_9
              · rcases e57 G with r8_11|b8_11
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 92384864213025 0 1 4 10 11 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 131967252467745 0 1 5 4 6 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 131968574656545 0 1 4 6 7 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                      · exact Or.inr (fast10 176439675868705 0 1 5 4 3 2 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_0 G b0_11))
                · rcases e15 G with r1_7|b1_7
                  · rcases e13 G with r1_5|b1_5
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 6619417516065 0 1 7 6 8 10 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 6627221870625 0 1 5 4 6 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 9019521994785 0 1 9 8 6 5 4 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_0 G r0_3))
                          · exact Or.inr (fast10 176512256193025 0 2 3 4 5 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 176512153441825 0 1 5 4 3 2 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 176511084024865 0 1 7 2 3 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_0 G b0_11))
              · rcases e44 G with r5_8|b5_8
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 131962975260705 0 1 4 5 8 6 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                  · exact Or.inr (fast10 176130325107745 0 1 9 2 3 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 176147620329505 0 1 9 8 5 4 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_11 (b11_0 G b0_11))
        · rcases e17 G with r1_9|b1_9
          · rcases e13 G with r1_5|b1_5
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 5525596311585 0 1 5 4 10 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 132164817948705 0 1 9 8 6 4 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                · rcases e24 G with r2_8|b2_8
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 6150396602145 0 1 5 4 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 130430734447105 0 2 3 7 6 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 111712980640000 2 3 7 6 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
            · rcases e24 G with r2_8|b2_8
              · rcases e57 G with r8_11|b8_11
                · rcases e33 G with r3_9|b3_9
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 4430661637665 0 1 4 10 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 94588069189665 0 1 4 5 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 131968574656545 0 1 4 6 7 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                        · exact Or.inr (fast10 167423851366945 0 1 5 9 8 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                  · exact Or.inr (fast10 186231798387745 0 1 5 2 3 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 113548603689505 0 1 5 9 8 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · exact Or.inr (fast10 186253273203745 0 1 5 2 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e31 G with r3_7|b3_7
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 75894337277985 0 1 4 11 10 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
              · exact Or.inr (fast10 113458410752545 0 1 9 5 4 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
            · exact Or.inr (fast10 186025641010465 0 1 9 5 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_475 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (r3_10 : G.red 3 10) (b0_11 : G.blue 0 11) (b2_5 : G.blue 2 5) (r1_8 : G.red 1 8) (b2_7 : G.blue 2 7) (r4_10 : G.red 4 10) (b0_3 : G.blue 0 3) (r6_9 : G.red 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e10 G with r1_2|b1_2
  · rcases e43 G with r5_7|b5_7
    · exact Or.inl (fast9 4438721114640 1 2 3 10 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_1 G r1_8))
    · rcases e57 G with r8_11|b8_11
      · exact Or.inl (fast9 92865917694480 1 2 3 10 11 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_1 G r1_4))
      · rcases e39 G with r4_9|b4_9
        · rcases e14 G with r1_6|b1_6
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 92397772419600 1 2 3 10 11 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_1 G r1_8))
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 4988185424400 1 2 3 10 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
              · rcases e30 G with r3_6|b3_6
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 506900005665 0 1 2 3 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 167568216502800 1 2 3 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                    · exact Or.inr (fast10 53139489663265 0 1 11 8 9 5 4 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 176511687995905 0 2 3 6 7 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 88468868868385 0 1 6 7 11 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
        · rcases e42 G with r5_6|b5_6
          · exact Or.inl (fast9 4986581103120 1 2 3 10 4 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_1 G r1_8))
          · exact Or.inr (fast10 176511435350785 0 3 2 7 6 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
  · rcases e52 G with r7_8|b7_8
    · rcases e47 G with r5_11|b5_11
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 148461258473505 0 1 4 6 7 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 76319542083600 1 4 5 11 10 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) r7_8 (r8_1 G r1_8))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 75907225247760 1 4 5 11 10 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_7 G) r7_8 (r8_1 G r1_8))
            · exact Or.inr (fast10 132561575625505 0 1 2 3 6 7 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_0 G b0_5))
      · rcases e32 G with r3_8|b3_8
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 4907403005985 0 1 4 10 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
          · rcases e57 G with r8_11|b8_11
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 93005235290145 0 1 4 10 11 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
              · rcases e30 G with r3_6|b3_6
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 7710633910305 0 1 8 7 6 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 73708198847760 1 4 10 11 2 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_1 G r1_8))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 148473885384720 1 4 5 7 6 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_1 G r1_8))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150663225103905 0 1 4 6 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e14 G with r1_6|b1_6
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 111083040948240 1 4 5 3 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 5538482184225 0 1 4 5 10 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) r3_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 94596722030625 0 1 4 6 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 4988436959265 0 1 4 10 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_3 G r3_10) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 169739126063905 0 1 2 3 5 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 3807639651600 1 4 10 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 57206968047120 1 4 11 10 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                                    · exact Or.inr (fast10 123808880411425 0 1 2 3 5 4 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e28 G with r3_4|b3_4
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 57215524687905 0 1 11 10 3 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_4 r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 8286149763105 0 1 4 7 6 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 169326494032705 0 3 2 1 6 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 148847515969825 0 1 6 7 5 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 169325923624225 0 1 6 7 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 57214702352400 1 4 11 10 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_1 G r1_8))
                                    · exact Or.inr (fast10 106215674152225 0 1 6 7 2 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 111713231832865 0 1 6 7 10 11 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 662557910305 0 1 6 7 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e42 G with r5_6|b5_6
                            · rcases e18 G with r1_10|b1_10
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 10411071133200 1 4 5 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 150664852423440 1 4 2 3 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_1 G r1_10))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 150663246077985 0 1 4 5 6 3 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) r3_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 73690490937360 1 3 10 11 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_1 G r1_4))
                                      · exact Or.inr (fast10 169760737211425 0 1 3 2 8 9 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 74184023648545 0 1 10 11 7 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 150939730378785 0 1 4 9 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 176285195567905 0 1 2 8 9 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 169687839146785 0 1 2 8 9 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 186180261905185 0 1 2 8 9 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e46 G with r5_10|b5_10
                  · rcases e6 G with r0_8|b0_8
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 5536351479585 0 1 4 5 10 3 2 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_6 r6_8 (r8_0 G r0_8))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 6087701102625 0 1 4 5 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 149122968470305 0 1 2 3 6 7 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 123808430179105 0 1 2 3 6 7 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 132630294053665 0 1 2 3 6 7 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_0 G b0_9))
            · rcases e42 G with r5_6|b5_6
              · rcases e28 G with r3_4|b3_4
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 9927368343585 0 1 4 5 6 7 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_10 (r10_0 G r0_10))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 94590363382800 1 4 3 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 167152949817360 1 4 5 6 7 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 3743215142160 1 4 10 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                          · rcases e4 G with r0_6|b0_6
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 111566221688865 0 1 4 3 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                              · rcases e37 G with r4_7|b4_7
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 6629433234465 0 1 4 2 3 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e22 G with r2_6|b2_6
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 6629436444705 0 1 5 4 3 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e51 G with r6_11|b6_11
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 6006662971425 0 1 4 3 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                          · exact Or.inr (fast10 169841800774945 0 1 5 4 2 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 141182710842145 0 1 2 4 5 9 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 53140177487905 0 1 11 8 9 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 169841267114785 0 1 2 7 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e20 G with r2_4|b2_4
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 6087696859920 1 4 2 3 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                                · exact Or.inr (fast10 132313350406945 0 1 2 5 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 141182459183905 0 1 2 4 5 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 169841317119265 0 1 6 7 2 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 158847761466145 0 1 2 3 4 5 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_0 G b0_7))
              · rcases e8 G with r0_10|b0_10
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 10403820306465 0 1 4 6 7 8 9 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_0 G r0_10))
                  · exact Or.inr (fast10 123517513253665 0 1 2 3 9 8 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_5 G b5_11) b5_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 169841350673185 0 1 2 7 6 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e4 G with r0_6|b0_6
          · rcases e42 G with r5_6|b5_6
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 4913593800225 0 1 4 10 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 6629433234465 0 1 4 2 3 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                · rcases e58 G with r9_10|b9_10
                  · rcases e37 G with r4_7|b4_7
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57756187164705 0 1 11 10 4 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 5942242639905 0 1 4 5 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 57763020842785 0 1 11 10 5 4 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                    · exact Or.inr (fast10 176358075941665 0 1 2 3 8 9 5 4 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 b7_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 113838113727265 0 1 2 4 5 11 10 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
            · exact Or.inr (fast10 176358209635105 0 1 2 3 8 9 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 141173871100705 0 1 2 3 8 9 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · rcases e20 G with r2_4|b2_4
      · rcases e18 G with r1_10|b1_10
        · rcases e31 G with r3_7|b3_7
          · exact Or.inl (fast9 10412443714320 1 4 2 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_1 G r1_10))
          · rcases e41 G with r4_11|b4_11
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 6629684892705 0 1 4 2 3 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 9905324328720 1 8 6 7 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_1 G r1_10))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 150847908959760 1 8 9 6 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_1 G r1_10))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 10183451772705 0 1 8 9 6 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 80479102863120 1 8 9 11 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_1 G r1_10))
                        · exact Or.inr (fast10 169876248347425 0 1 2 3 6 7 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) b5_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 176503384982305 0 1 2 3 6 7 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 176430017757985 0 1 2 3 7 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 74175435811105 0 1 10 11 7 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
      · rcases e8 G with r0_10|b0_10
        · rcases e30 G with r3_6|b3_6
          · rcases e51 G with r6_11|b6_11
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 10411068053025 0 1 4 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e46 G with r5_10|b5_10
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 10183460216865 0 1 8 9 6 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                  · exact Or.inr (fast10 176439679075105 0 1 2 3 4 5 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_0 G b0_11))
                · rcases e17 G with r1_9|b1_9
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 10411105800225 0 1 4 5 3 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 10412447957025 0 1 4 5 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 150976765243425 0 1 3 6 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 10411073482785 0 1 3 6 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 186115554280225 0 1 2 9 8 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 176439679071265 0 1 3 2 4 5 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 176439678092065 0 1 2 3 5 4 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 186042154419745 0 1 9 8 7 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 176366546060065 0 1 2 4 5 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 444685656865 0 1 2 4 5 9 8 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
        · exact Or.inr (fast10 169769325298465 0 1 2 4 5 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_476 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_4 : G.red 1 4) (r6_8 : G.red 6 8) (r3_10 : G.red 3 10) (b0_11 : G.blue 0 11) (b2_5 : G.blue 2 5) (r1_8 : G.red 1 8) (b2_7 : G.blue 2 7) (r4_10 : G.red 4 10) (b0_3 : G.blue 0 3) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · rcases e46 G with r5_10|b5_10
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 167486595167760 1 4 6 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11))
      · rcases e5 G with r0_7|b0_7
        · rcases e38 G with r4_8|b4_8
          · exact Or.inl (fast9 57207225188385 0 1 11 10 5 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
          · exact Or.inr (fast10 176431221252865 0 3 2 5 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
        · rcases e28 G with r3_4|b3_4
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 167341673836560 1 8 9 7 6 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e11 G with r1_3|b1_3
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 5051004629025 0 1 3 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_5 G r5_10) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 167134415442960 1 8 6 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 8285870956560 1 3 7 6 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 167157279432720 1 3 4 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 5942494306320 1 3 4 5 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e57 G with r8_11|b8_11
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 7112622354465 0 1 3 4 5 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 5523455357985 0 1 3 2 10 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 127912724996880 1 3 2 10 9 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) (r4_1 G r1_4))
                                      · rcases e38 G with r4_8|b4_8
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 167143038919440 1 3 2 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                                          · rcases e18 G with r1_10|b1_10
                                            · rcases e54 G with r7_10|b7_10
                                              · rcases e39 G with r4_9|b4_9
                                                · exact Or.inl (fast9 163243122631440 1 3 2 10 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_1 G r1_11))
                                                · exact Or.inr (fast10 176429481870625 0 1 7 3 2 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                                              · exact Or.inr (fast10 92875184449825 0 1 7 10 11 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 74356777580065 0 1 10 11 5 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                        · exact Or.inr (fast10 653814875425 0 1 7 3 2 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 4438720127760 1 3 2 10 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_1 G r1_8))
                                  · exact Or.inr (fast10 176512003547905 0 3 2 5 4 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 167632657720080 1 3 2 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_1 G r1_11))
                                  · exact Or.inr (fast10 186161941645345 0 1 7 6 9 5 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186325081065505 0 1 7 5 4 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e6 G with r0_8|b0_8
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 6637743255585 0 1 3 4 5 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                              · exact Or.inr (fast10 113939195437825 0 3 2 5 4 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 106216559026945 0 3 2 5 4 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 74356896401185 0 1 10 11 4 5 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_9 (b9_0 G b0_9))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 167157275304720 1 3 2 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 73707952676880 1 3 10 11 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_1 G r1_8))
                          · exact Or.inr (fast10 113802294338305 0 3 2 4 5 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 186368953492225 0 3 2 5 4 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e54 G with r7_10|b7_10
                · rcases e44 G with r5_8|b5_8
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 6152121434145 0 1 4 3 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 62700203016225 0 1 11 4 5 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 123834801206305 0 1 3 2 5 4 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 169739377718305 0 1 3 2 5 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 176431221978145 0 1 3 2 5 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 186232052134945 0 1 3 2 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e10 G with r1_2|b1_2
            · rcases e44 G with r5_8|b5_8
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 8835913101840 1 2 3 7 6 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_1 G r1_8))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 4438152917520 1 2 3 10 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_1 G r1_8))
                  · exact Or.inr (fast10 186232052396545 0 2 3 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 176431222239745 0 2 3 4 5 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 176405453554465 0 1 2 3 4 5 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
    · rcases e6 G with r0_8|b0_8
      · rcases e44 G with r5_8|b5_8
        · rcases e31 G with r3_7|b3_7
          · exact Or.inl (fast9 167144645095440 1 4 5 8 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_1 G r1_11))
          · rcases e17 G with r1_9|b1_9
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 57213268219425 0 1 11 10 3 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_0 G r0_8))
              · rcases e11 G with r1_3|b1_3
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 167155905930000 1 3 2 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 6841891771425 0 1 9 2 3 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 73691310792720 1 3 10 11 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7))
                          · exact Or.inr (fast10 132311645036800 2 3 7 6 9 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                        · exact Or.inr (fast10 186161943741985 0 1 7 6 9 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_2 G b2_9) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186325688918785 0 3 2 6 7 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 176405453550625 0 1 3 2 4 5 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 186025041225505 0 1 9 6 7 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186261012751105 0 3 2 7 6 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 111714116838145 0 3 2 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
  · rcases e20 G with r2_4|b2_4
    · rcases e54 G with r7_10|b7_10
      · rcases e44 G with r5_8|b5_8
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 6629684892705 0 1 4 2 3 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
          · rcases e41 G with r4_11|b4_11
            · rcases e46 G with r5_10|b5_10
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 7249912353825 0 1 4 2 3 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 6822427173120 2 3 9 8 5 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 6611364575265 0 1 8 6 7 10 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_0 G r0_4))
                    · exact Or.inr (fast10 53190042744865 0 1 11 7 6 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 57589191715105 0 1 11 10 5 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 53191145466145 0 1 11 4 5 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 53220105824545 0 1 11 7 6 9 8 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 57657092253985 0 1 11 10 7 6 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
    · exact Or.inr (fast10 53190040529185 0 1 11 7 6 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
end WildCycles.Offset
