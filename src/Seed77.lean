import WMCore
set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16384
namespace WildCycles

theorem seed77 (G : Game 9) : Has 9 7 G.red ∨ Has 9 7 G.blue := by
  have w0 := G.pair (a := 0) (b := 1) (by decide) (by decide) ⟨rfl,by decide⟩
  have w2 := G.pair (a := 2) (b := 3) (by decide) (by decide) ⟨rfl,by decide⟩
  have w4 := G.pair (a := 4) (b := 5) (by decide) (by decide) ⟨rfl,by decide⟩
  have w6 := G.pair (a := 6) (b := 7) (by decide) (by decide) ⟨rfl,by decide⟩
  rcases G.cover 0 2 (by decide) (by decide) (by decide) with r0_2|b0_2
  · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r4_6|b4_6
    · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r1_5|b1_5
      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
        · exact Or.inl (cyc7 0 1 5 4 6 7 2 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_6 w6.1 (G.rsymm _ _ r2_7) (G.rsymm _ _ r0_2))
        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
          · exact Or.inl (cyc7 0 1 5 4 6 3 2 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r3_6) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
          · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r3_7|b3_7
            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
              · exact Or.inl (cyc7 0 2 3 7 6 4 5 (by decide) r0_2 w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r0_5))
              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                · exact Or.inl (cyc7 0 1 5 4 7 3 2 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                    · exact Or.inl (cyc7 0 2 3 1 5 4 6 (by decide) r0_2 w2.1 (G.rsymm _ _ r1_3) r1_5 (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r0_6))
                    · exact Or.inr (cyc7 0 5 4 7 2 3 6 (by decide) b0_5 (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ b2_7) w2.2 b3_6 (G.bsymm _ _ b0_6))
                  · exact Or.inr (cyc7 0 1 3 2 7 4 5 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ b4_7) w4.2 (G.bsymm _ _ b0_5))
            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
              · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                · exact Or.inl (cyc7 0 1 7 6 4 3 2 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                  · exact Or.inl (cyc7 0 1 7 6 4 5 2 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                    · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                      · exact Or.inl (cyc7 0 2 3 1 5 4 6 (by decide) r0_2 w2.1 (G.rsymm _ _ r1_3) r1_5 (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r0_6))
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                          · exact Or.inl (cyc7 0 2 4 5 1 7 6 (by decide) r0_2 r2_4 w4.1 (G.rsymm _ _ r1_5) r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                              · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                · exact Or.inl (cyc7 0 1 5 8 7 6 4 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                  · exact Or.inl (cyc7 0 1 7 6 4 8 5 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r0_5))
                                  · exact Or.inr (cyc7 2 3 6 7 8 4 5 (by decide) w2.2 b3_6 w6.2 b7_8 (G.bsymm _ _ b4_8) w4.2 (G.bsymm _ _ b2_5))
                              · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                  · exact Or.inl (cyc7 0 1 7 8 6 4 5 (by decide) w0.1 r1_7 r7_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r0_5))
                                  · exact Or.inr (cyc7 2 3 6 7 8 5 4 (by decide) w2.2 b3_6 w6.2 b7_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4))
                                · exact Or.inr (cyc7 2 3 4 5 8 6 7 (by decide) w2.2 b3_4 w4.2 b5_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b2_7))
                            · exact Or.inr (cyc7 0 1 3 6 7 2 4 (by decide) w0.2 b1_3 b3_6 w6.2 (G.bsymm _ _ b2_7) b2_4 (G.bsymm _ _ b0_4))
                        · exact Or.inr (cyc7 0 1 3 6 7 2 5 (by decide) w0.2 b1_3 b3_6 w6.2 (G.bsymm _ _ b2_7) b2_5 (G.bsymm _ _ b0_5))
                    · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                      · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                            · exact Or.inl (cyc7 0 2 6 7 1 4 5 (by decide) r0_2 r2_6 w6.1 (G.rsymm _ _ r1_7) r1_4 w4.1 (G.rsymm _ _ r0_5))
                            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                              · exact Or.inl (cyc7 0 2 3 1 7 6 4 (by decide) r0_2 w2.1 (G.rsymm _ _ r1_3) r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                              · exact Or.inr (cyc7 0 1 3 4 5 2 6 (by decide) w0.2 b1_3 b3_4 w4.2 (G.bsymm _ _ b2_5) b2_6 (G.bsymm _ _ b0_6))
                          · exact Or.inr (cyc7 0 5 4 3 2 7 6 (by decide) b0_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                        · exact Or.inr (cyc7 0 4 5 2 3 7 6 (by decide) b0_4 w4.2 (G.bsymm _ _ b2_5) w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                      · exact Or.inr (cyc7 0 1 4 3 2 7 6 (by decide) w0.2 b1_4 (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                    · exact Or.inl (cyc7 0 1 5 6 4 3 2 (by decide) w0.1 r1_5 r5_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                    · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                        · exact Or.inl (cyc7 0 2 3 1 5 6 4 (by decide) r0_2 w2.1 (G.rsymm _ _ r1_3) r1_5 r5_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                        · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · exact Or.inl (cyc7 0 1 5 6 7 8 2 (by decide) w0.1 r1_5 r5_6 w6.1 r7_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                            · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                              · exact Or.inl (cyc7 0 1 5 4 6 8 2 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_6 r6_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                              · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                  · exact Or.inl (cyc7 0 1 5 6 4 8 2 (by decide) w0.1 r1_5 r5_6 (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                    · exact Or.inl (cyc7 0 1 6 4 5 8 2 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) w4.1 r5_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                                    · exact Or.inr (cyc7 1 6 8 4 3 2 7 (by decide) b1_6 b6_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ b1_7))
                                · exact Or.inr (cyc7 1 3 4 5 8 6 7 (by decide) b1_3 b3_4 w4.2 b5_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b1_7))
                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                              · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                · exact Or.inl (cyc7 0 1 5 4 6 7 8 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                  · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                    · exact Or.inl (cyc7 0 2 3 8 5 6 4 (by decide) r0_2 w2.1 r3_8 (G.rsymm _ _ r5_8) r5_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                      · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                                          · exact Or.inl (cyc7 0 2 1 4 6 5 8 (by decide) r0_2 (G.rsymm _ _ r1_2) r1_4 r4_6 (G.rsymm _ _ r5_6) r5_8 (G.rsymm _ _ r0_8))
                                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                            · exact Or.inl (cyc7 0 1 4 6 7 5 2 (by decide) w0.1 r1_4 r4_6 w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                                            · exact Or.inr (cyc7 1 2 8 3 4 5 7 (by decide) b1_2 b2_8 (G.bsymm _ _ b3_8) b3_4 w4.2 b5_7 (G.bsymm _ _ b1_7))
                                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                            · exact Or.inl (cyc7 0 1 5 2 4 6 8 (by decide) w0.1 r1_5 (G.rsymm _ _ r2_5) r2_4 r4_6 r6_8 (G.rsymm _ _ r0_8))
                                            · exact Or.inr (cyc7 1 4 3 2 8 6 7 (by decide) b1_4 (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b1_7))
                                          · exact Or.inr (cyc7 1 3 6 7 8 2 4 (by decide) b1_3 b3_6 w6.2 b7_8 (G.bsymm _ _ b2_8) b2_4 (G.bsymm _ _ b1_4))
                                      · exact Or.inr (cyc7 0 1 3 2 8 7 6 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                  · exact Or.inr (cyc7 1 3 4 5 2 8 7 (by decide) b1_3 b3_4 w4.2 (G.bsymm _ _ b2_5) b2_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b1_7))
                              · exact Or.inr (cyc7 1 3 4 5 8 2 7 (by decide) b1_3 b3_4 w4.2 b5_8 (G.bsymm _ _ b2_8) b2_7 (G.bsymm _ _ b1_7))
                            · exact Or.inr (cyc7 0 1 3 6 7 2 8 (by decide) w0.2 b1_3 b3_6 w6.2 (G.bsymm _ _ b2_7) b2_8 (G.bsymm _ _ b0_8))
                      · exact Or.inr (cyc7 0 1 7 2 3 4 5 (by decide) w0.2 b1_7 (G.bsymm _ _ b2_7) w2.2 b3_4 w4.2 (G.bsymm _ _ b0_5))
                  · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                    · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                      · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                        · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                          · exact Or.inl (cyc7 0 1 5 4 6 8 2 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_6 r6_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · exact Or.inl (cyc7 0 1 4 6 7 8 2 (by decide) w0.1 r1_4 r4_6 w6.1 r7_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                            · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                              · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                · exact Or.inl (cyc7 0 1 4 8 2 3 5 (by decide) w0.1 r1_4 r4_8 (G.rsymm _ _ r2_8) w2.1 r3_5 (G.rsymm _ _ r0_5))
                                · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                                  · exact Or.inl (cyc7 0 1 5 4 8 2 3 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r2_8) w2.1 (G.rsymm _ _ r0_3))
                                  · exact Or.inr (cyc7 0 1 7 8 6 5 3 (by decide) w0.2 b1_7 b7_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b5_6) (G.bsymm _ _ b3_5) (G.bsymm _ _ b0_3))
                              · exact Or.inr (cyc7 2 3 6 5 4 8 7 (by decide) w2.2 b3_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b2_7))
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                            · exact Or.inl (cyc7 0 1 5 4 8 3 2 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                            · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                              · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                · exact Or.inl (cyc7 0 1 5 4 6 7 8 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                    · exact Or.inl (cyc7 0 1 5 7 6 4 2 (by decide) w0.1 r1_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r2_4) (G.rsymm _ _ r0_2))
                                    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                        · exact Or.inl (cyc7 0 1 5 3 2 4 8 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) (G.rsymm _ _ w2.1) r2_4 r4_8 (G.rsymm _ _ r0_8))
                                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                            · exact Or.inl (cyc7 0 2 3 1 5 4 6 (by decide) r0_2 w2.1 (G.rsymm _ _ r1_3) r1_5 (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r0_6))
                                            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                              · exact Or.inl (cyc7 0 2 6 4 5 1 8 (by decide) r0_2 r2_6 (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r1_5) r1_8 (G.rsymm _ _ r0_8))
                                              · exact Or.inr (cyc7 1 3 5 6 2 8 7 (by decide) b1_3 b3_5 b5_6 (G.bsymm _ _ b2_6) b2_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b1_7))
                                          · exact Or.inr (cyc7 0 1 7 2 3 5 6 (by decide) w0.2 b1_7 (G.bsymm _ _ b2_7) w2.2 b3_5 b5_6 (G.bsymm _ _ b0_6))
                                      · exact Or.inr (cyc7 1 7 5 6 3 2 8 (by decide) b1_7 (G.bsymm _ _ b5_7) b5_6 (G.bsymm _ _ b3_6) (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b1_8))
                                  · exact Or.inr (cyc7 2 3 8 7 6 5 4 (by decide) w2.2 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b5_6) (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4))
                              · exact Or.inr (cyc7 0 1 7 6 3 2 8 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b3_6) (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b0_8))
                          · exact Or.inr (cyc7 2 3 7 6 5 4 8 (by decide) w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b5_6) (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b2_8))
                      · exact Or.inr (cyc7 1 4 5 6 3 2 7 (by decide) b1_4 w4.2 b5_6 (G.bsymm _ _ b3_6) (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ b1_7))
                    · exact Or.inr (cyc7 0 1 7 2 3 6 5 (by decide) w0.2 b1_7 (G.bsymm _ _ b2_7) w2.2 b3_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ b0_5))
                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                    · exact Or.inl (cyc7 0 1 6 4 5 3 2 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r3_5) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                          · exact Or.inl (cyc7 0 1 5 7 6 4 2 (by decide) w0.1 r1_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r2_4) (G.rsymm _ _ r0_2))
                          · exact Or.inr (cyc7 0 1 6 3 7 5 4 (by decide) w0.2 b1_6 (G.bsymm _ _ b3_6) b3_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                        · exact Or.inr (cyc7 0 1 6 3 7 2 4 (by decide) w0.2 b1_6 (G.bsymm _ _ b3_6) b3_7 (G.bsymm _ _ b2_7) b2_4 (G.bsymm _ _ b0_4))
                      · exact Or.inr (cyc7 0 1 6 3 2 5 4 (by decide) w0.2 b1_6 (G.bsymm _ _ b3_6) (G.bsymm _ _ w2.2) b2_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                  · exact Or.inr (cyc7 0 1 7 2 3 5 4 (by decide) w0.2 b1_7 (G.bsymm _ _ b2_7) w2.2 b3_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r3_7|b3_7
        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
          · exact Or.inl (cyc7 0 2 3 7 6 4 5 (by decide) r0_2 w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r0_5))
          · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
            · exact Or.inl (cyc7 0 1 4 6 7 3 2 (by decide) w0.1 r1_4 r4_6 w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                · exact Or.inl (cyc7 0 1 7 6 4 5 2 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                  · exact Or.inl (cyc7 0 1 7 6 4 3 2 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                    · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                      · exact Or.inl (cyc7 0 2 3 7 5 4 6 (by decide) r0_2 w2.1 r3_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r0_6))
                      · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                          · exact Or.inl (cyc7 0 1 7 3 2 4 6 (by decide) w0.1 r1_7 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) r2_4 r4_6 (G.rsymm _ _ r0_6))
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                · exact Or.inl (cyc7 0 1 8 3 7 6 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r3_8) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) (G.rsymm _ _ r0_2))
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                  · exact Or.inl (cyc7 0 1 7 3 8 2 6 (by decide) w0.1 r1_7 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r2_8) r2_6 (G.rsymm _ _ r0_6))
                                  · exact Or.inr (cyc7 0 1 8 2 3 4 5 (by decide) w0.2 b1_8 (G.bsymm _ _ b2_8) w2.2 b3_4 w4.2 (G.bsymm _ _ b0_5))
                              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                  · exact Or.inl (cyc7 0 2 3 6 7 1 8 (by decide) r0_2 w2.1 r3_6 w6.1 (G.rsymm _ _ r1_7) r1_8 (G.rsymm _ _ r0_8))
                                  · exact Or.inr (cyc7 0 1 8 3 2 4 5 (by decide) w0.2 b1_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) b2_4 w4.2 (G.bsymm _ _ b0_5))
                                · exact Or.inr (cyc7 0 1 4 5 2 3 8 (by decide) w0.2 b1_4 w4.2 (G.bsymm _ _ b2_5) w2.2 b3_8 (G.bsymm _ _ b0_8))
                            · exact Or.inr (cyc7 0 1 4 2 6 7 5 (by decide) w0.2 b1_4 (G.bsymm _ _ b2_4) b2_6 w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ b0_5))
                        · exact Or.inr (cyc7 0 1 4 3 6 7 5 (by decide) w0.2 b1_4 (G.bsymm _ _ b3_4) b3_6 w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ b0_5))
                    · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                            · exact Or.inl (cyc7 0 1 7 2 3 6 4 (by decide) w0.1 r1_7 (G.rsymm _ _ r2_7) w2.1 r3_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                              · exact Or.inl (cyc7 0 1 7 5 4 6 2 (by decide) w0.1 r1_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r2_6) (G.rsymm _ _ r0_2))
                              · exact Or.inr (cyc7 0 4 3 2 5 7 6 (by decide) b0_4 (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                          · exact Or.inr (cyc7 0 1 4 5 2 3 6 (by decide) w0.2 b1_4 w4.2 (G.bsymm _ _ b2_5) w2.2 b3_6 (G.bsymm _ _ b0_6))
                        · exact Or.inr (cyc7 0 1 5 4 3 2 6 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b0_6))
                      · exact Or.inr (cyc7 0 1 4 3 2 7 6 (by decide) w0.2 b1_4 (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                    · exact Or.inl (cyc7 0 2 5 4 6 7 3 (by decide) r0_2 r2_5 (G.rsymm _ _ w4.1) r4_6 w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ r0_3))
                    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                        · exact Or.inl (cyc7 0 2 6 4 5 7 3 (by decide) r0_2 r2_6 (G.rsymm _ _ r4_6) w4.1 r5_7 (G.rsymm _ _ r3_7) (G.rsymm _ _ r0_3))
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                          · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                            · exact Or.inl (cyc7 0 1 8 4 6 2 3 (by decide) w0.1 r1_8 (G.rsymm _ _ r4_8) r4_6 (G.rsymm _ _ r2_6) w2.1 (G.rsymm _ _ r0_3))
                            · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                              · exact Or.inl (cyc7 0 2 3 7 6 4 8 (by decide) r0_2 w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r0_8))
                              · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                  · exact Or.inl (cyc7 0 2 8 4 6 7 3 (by decide) r0_2 r2_8 (G.rsymm _ _ r4_8) r4_6 w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ r0_3))
                                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                    · exact Or.inl (cyc7 0 2 3 8 4 6 7 (by decide) r0_2 w2.1 r3_8 (G.rsymm _ _ r4_8) r4_6 w6.1 (G.rsymm _ _ r0_7))
                                    · exact Or.inr (cyc7 0 7 1 4 5 2 8 (by decide) b0_7 (G.bsymm _ _ b1_7) b1_4 w4.2 (G.bsymm _ _ b2_5) b2_8 (G.bsymm _ _ b0_8))
                                · exact Or.inr (cyc7 0 1 4 5 2 3 8 (by decide) w0.2 b1_4 w4.2 (G.bsymm _ _ b2_5) w2.2 b3_8 (G.bsymm _ _ b0_8))
                          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                · exact Or.inl (cyc7 0 1 8 3 7 6 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r3_8) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) (G.rsymm _ _ r0_2))
                                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                  · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                    · exact Or.inl (cyc7 0 2 6 4 5 8 3 (by decide) r0_2 r2_6 (G.rsymm _ _ r4_6) w4.1 r5_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ r0_3))
                                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                          · exact Or.inl (cyc7 0 2 7 4 3 8 6 (by decide) r0_2 r2_7 (G.rsymm _ _ r4_7) (G.rsymm _ _ r3_4) r3_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r0_6))
                                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                            · exact Or.inl (cyc7 0 1 3 4 6 7 2 (by decide) w0.1 r1_3 r3_4 r4_6 w6.1 (G.rsymm _ _ r2_7) (G.rsymm _ _ r0_2))
                                            · exact Or.inr (cyc7 1 3 2 5 7 4 8 (by decide) b1_3 (G.bsymm _ _ w2.2) b2_5 b5_7 (G.bsymm _ _ b4_7) b4_8 (G.bsymm _ _ b1_8))
                                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                            · exact Or.inl (cyc7 0 2 4 3 7 6 8 (by decide) r0_2 r2_4 (G.rsymm _ _ r3_4) r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r0_8))
                                            · exact Or.inr (cyc7 0 1 7 2 5 4 8 (by decide) w0.2 b1_7 (G.bsymm _ _ b2_7) b2_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b0_8))
                                          · exact Or.inr (cyc7 0 1 7 2 4 8 5 (by decide) w0.2 b1_7 (G.bsymm _ _ b2_7) b2_4 b4_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b0_5))
                                      · exact Or.inr (cyc7 0 1 4 8 5 7 6 (by decide) w0.2 b1_4 b4_8 (G.bsymm _ _ b5_8) b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                  · exact Or.inr (cyc7 0 1 8 4 3 2 5 (by decide) w0.2 b1_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_5 (G.bsymm _ _ b0_5))
                              · exact Or.inr (cyc7 0 1 4 8 3 2 5 (by decide) w0.2 b1_4 b4_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) b2_5 (G.bsymm _ _ b0_5))
                            · exact Or.inr (cyc7 0 1 4 8 6 7 5 (by decide) w0.2 b1_4 b4_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ b0_5))
                      · exact Or.inr (cyc7 0 1 7 6 3 2 5 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b3_6) (G.bsymm _ _ w2.2) b2_5 (G.bsymm _ _ b0_5))
                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                    · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                      · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                        · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                          · exact Or.inl (cyc7 0 2 3 7 6 4 8 (by decide) r0_2 w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r0_8))
                          · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                            · exact Or.inl (cyc7 0 1 8 4 6 3 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r4_8) r4_6 (G.rsymm _ _ r3_6) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                              · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                · exact Or.inl (cyc7 2 6 7 3 5 4 8 (by decide) r2_6 w6.1 (G.rsymm _ _ r3_7) r3_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r2_8))
                                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                                  · exact Or.inl (cyc7 2 3 7 6 5 4 8 (by decide) w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r5_6) (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r2_8))
                                  · exact Or.inr (cyc7 0 3 5 6 7 1 8 (by decide) b0_3 b3_5 b5_6 w6.2 (G.bsymm _ _ b1_7) b1_8 (G.bsymm _ _ b0_8))
                              · exact Or.inr (cyc7 0 3 2 8 1 4 5 (by decide) b0_3 (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b1_8) b1_4 w4.2 (G.bsymm _ _ b0_5))
                        · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                          · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                            · exact Or.inl (cyc7 2 3 7 6 4 5 8 (by decide) w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) w4.1 r5_8 (G.rsymm _ _ r2_8))
                            · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                · exact Or.inl (cyc7 0 1 8 6 3 7 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r3_6) r3_7 (G.rsymm _ _ r2_7) (G.rsymm _ _ r0_2))
                                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                    · exact Or.inl (cyc7 0 1 3 7 6 4 2 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r2_4) (G.rsymm _ _ r0_2))
                                    · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                        · exact Or.inl (cyc7 2 3 5 4 6 7 8 (by decide) w2.1 r3_5 (G.rsymm _ _ w4.1) r4_6 w6.1 r7_8 (G.rsymm _ _ r2_8))
                                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                            · exact Or.inl (cyc7 0 2 3 7 5 4 6 (by decide) r0_2 w2.1 r3_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r0_6))
                                            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                              · exact Or.inl (cyc7 0 2 3 7 8 6 4 (by decide) r0_2 w2.1 r3_7 r7_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                                              · exact Or.inr (cyc7 0 3 1 7 5 8 4 (by decide) b0_3 (G.bsymm _ _ b1_3) b1_7 (G.bsymm _ _ b5_7) b5_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b0_4))
                                          · exact Or.inr (cyc7 0 3 5 4 1 7 6 (by decide) b0_3 b3_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b1_4) b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                      · exact Or.inr (cyc7 0 3 1 7 8 4 5 (by decide) b0_3 (G.bsymm _ _ b1_3) b1_7 b7_8 (G.bsymm _ _ b4_8) w4.2 (G.bsymm _ _ b0_5))
                                  · exact Or.inr (cyc7 0 1 5 8 4 2 3 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b2_4) w2.2 (G.bsymm _ _ b0_3))
                              · exact Or.inr (cyc7 0 1 7 6 8 4 5 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b4_8) w4.2 (G.bsymm _ _ b0_5))
                          · exact Or.inr (cyc7 0 1 5 4 8 2 3 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b2_8) w2.2 (G.bsymm _ _ b0_3))
                      · exact Or.inr (cyc7 0 3 2 7 1 4 5 (by decide) b0_3 (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ b1_7) b1_4 w4.2 (G.bsymm _ _ b0_5))
                    · exact Or.inr (cyc7 0 3 6 7 1 4 5 (by decide) b0_3 b3_6 w6.2 (G.bsymm _ _ b1_7) b1_4 w4.2 (G.bsymm _ _ b0_5))
                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                    · exact Or.inl (cyc7 0 2 3 5 4 6 7 (by decide) r0_2 w2.1 r3_5 (G.rsymm _ _ w4.1) r4_6 w6.1 (G.rsymm _ _ r0_7))
                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                          · exact Or.inl (cyc7 0 1 3 7 6 4 2 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r2_4) (G.rsymm _ _ r0_2))
                          · exact Or.inr (cyc7 0 5 1 3 2 6 7 (by decide) b0_5 (G.bsymm _ _ b1_5) b1_3 (G.bsymm _ _ w2.2) b2_6 w6.2 (G.bsymm _ _ b0_7))
                        · exact Or.inr (cyc7 0 1 5 4 2 6 7 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4) b2_6 w6.2 (G.bsymm _ _ b0_7))
                      · exact Or.inr (cyc7 0 1 4 3 2 6 7 (by decide) w0.2 b1_4 (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_6 w6.2 (G.bsymm _ _ b0_7))
                  · exact Or.inr (cyc7 0 1 7 6 2 3 5 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) w2.2 b3_5 (G.bsymm _ _ b0_5))
        · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
            · exact Or.inl (cyc7 0 2 3 5 4 6 7 (by decide) r0_2 w2.1 r3_5 (G.rsymm _ _ w4.1) r4_6 w6.1 (G.rsymm _ _ r0_7))
            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
              · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                · exact Or.inl (cyc7 0 1 2 3 4 6 7 (by decide) w0.1 r1_2 w2.1 r3_4 r4_6 w6.1 (G.rsymm _ _ r0_7))
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                  · exact Or.inl (cyc7 0 2 3 4 5 6 7 (by decide) r0_2 w2.1 r3_4 w4.1 r5_6 w6.1 (G.rsymm _ _ r0_7))
                  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                      · exact Or.inl (cyc7 0 2 3 4 1 6 7 (by decide) r0_2 w2.1 r3_4 (G.rsymm _ _ r1_4) r1_6 w6.1 (G.rsymm _ _ r0_7))
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                        · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · exact Or.inl (cyc7 0 1 4 3 2 8 7 (by decide) w0.1 r1_4 (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r0_7))
                            · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                              · exact Or.inl (cyc7 0 1 4 7 6 8 2 (by decide) w0.1 r1_4 r4_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                              · exact Or.inr (cyc7 1 2 3 7 8 6 5 (by decide) b1_2 w2.2 b3_7 b7_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b5_6) (G.bsymm _ _ b1_5))
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                              · exact Or.inl (cyc7 0 2 3 4 6 7 8 (by decide) r0_2 w2.1 r3_4 r4_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                              · exact Or.inr (cyc7 0 1 6 5 3 2 8 (by decide) w0.2 b1_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ b3_5) (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b0_8))
                            · exact Or.inr (cyc7 1 2 8 7 3 5 6 (by decide) b1_2 b2_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b3_7) b3_5 b5_6 (G.bsymm _ _ b1_6))
                        · exact Or.inr (cyc7 1 2 3 5 4 7 6 (by decide) b1_2 w2.2 b3_5 (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b1_6))
                    · exact Or.inr (cyc7 1 2 3 7 6 5 4 (by decide) b1_2 w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b5_6) (G.bsymm _ _ w4.2) (G.bsymm _ _ b1_4))
              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                      · exact Or.inl (cyc7 0 1 7 6 4 5 2 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                        · exact Or.inl (cyc7 0 1 6 4 5 2 3 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r2_5) w2.1 (G.rsymm _ _ r0_3))
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                          · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                            · exact Or.inl (cyc7 0 1 6 4 8 5 2 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                            · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                              · exact Or.inl (cyc7 0 1 6 8 4 5 2 (by decide) w0.1 r1_6 r6_8 (G.rsymm _ _ r4_8) w4.1 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                              · exact Or.inr (cyc7 0 1 5 8 6 7 3 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ b0_3))
                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                              · exact Or.inl (cyc7 0 1 6 4 5 2 8 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r2_5) r2_8 (G.rsymm _ _ r0_8))
                              · exact Or.inr (cyc7 0 1 5 4 8 2 3 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b2_8) w2.2 (G.bsymm _ _ b0_3))
                            · exact Or.inr (cyc7 0 1 7 3 5 4 8 (by decide) w0.2 b1_7 (G.bsymm _ _ b3_7) b3_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b0_8))
                    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                      · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                        · exact Or.inl (cyc7 0 1 8 5 4 6 7 (by decide) w0.1 r1_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) r4_6 w6.1 (G.rsymm _ _ r0_7))
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                            · exact Or.inl (cyc7 0 1 6 4 8 3 2 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                              · exact Or.inl (cyc7 0 2 4 8 1 6 7 (by decide) r0_2 r2_4 r4_8 (G.rsymm _ _ r1_8) r1_6 w6.1 (G.rsymm _ _ r0_7))
                              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                  · exact Or.inl (cyc7 0 1 6 7 5 4 8 (by decide) w0.1 r1_6 w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r0_8))
                                  · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                    · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                      · exact Or.inl (cyc7 0 2 3 1 6 4 8 (by decide) r0_2 w2.1 (G.rsymm _ _ r1_3) r1_6 (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r0_8))
                                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                          · exact Or.inl (cyc7 0 1 8 4 7 6 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r4_8) r4_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) (G.rsymm _ _ r0_2))
                                          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                                              · exact Or.inl (cyc7 0 2 1 8 4 6 7 (by decide) r0_2 (G.rsymm _ _ r1_2) r1_8 (G.rsymm _ _ r4_8) r4_6 w6.1 (G.rsymm _ _ r0_7))
                                              · exact Or.inr (cyc7 1 2 4 7 3 8 5 (by decide) b1_2 b2_4 b4_7 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b1_5))
                                            · exact Or.inr (cyc7 0 1 3 2 5 7 4 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_5 b5_7 (G.bsymm _ _ b4_7) (G.bsymm _ _ b0_4))
                                        · exact Or.inr (cyc7 1 3 4 2 6 7 5 (by decide) b1_3 b3_4 (G.bsymm _ _ b2_4) b2_6 w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ b1_5))
                                    · exact Or.inr (cyc7 2 3 7 6 8 5 4 (by decide) w2.2 b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4))
                                · exact Or.inr (cyc7 0 1 5 2 4 3 8 (by decide) w0.2 b1_5 (G.bsymm _ _ b2_5) b2_4 (G.bsymm _ _ b3_4) b3_8 (G.bsymm _ _ b0_8))
                          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                              · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                · exact Or.inl (cyc7 0 1 8 7 6 4 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r2_4) (G.rsymm _ _ r0_2))
                                · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                  · exact Or.inl (cyc7 0 2 3 1 6 8 7 (by decide) r0_2 w2.1 (G.rsymm _ _ r1_3) r1_6 r6_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r0_7))
                                  · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                    · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                      · exact Or.inl (cyc7 0 1 6 4 5 7 8 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) w4.1 r5_7 r7_8 (G.rsymm _ _ r0_8))
                                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                            · exact Or.inl (cyc7 0 1 6 2 3 8 7 (by decide) w0.1 r1_6 (G.rsymm _ _ r2_6) w2.1 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r0_7))
                                            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                                              · exact Or.inl (cyc7 0 2 1 8 7 6 4 (by decide) r0_2 (G.rsymm _ _ r1_2) r1_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                                              · exact Or.inr (cyc7 1 2 4 8 3 7 5 (by decide) b1_2 b2_4 b4_8 (G.bsymm _ _ b3_8) b3_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ b1_5))
                                          · exact Or.inr (cyc7 0 1 3 2 5 8 4 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_5 b5_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b0_4))
                                        · exact Or.inr (cyc7 1 3 4 2 6 7 5 (by decide) b1_3 b3_4 (G.bsymm _ _ b2_4) b2_6 w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ b1_5))
                                    · exact Or.inr (cyc7 0 1 3 2 4 5 8 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_4 w4.2 b5_8 (G.bsymm _ _ b0_8))
                              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                  · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                    · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                      · exact Or.inl (cyc7 0 1 7 6 2 3 8 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) w2.1 r3_8 (G.rsymm _ _ r0_8))
                                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                        · exact Or.inl (cyc7 0 2 4 6 7 1 8 (by decide) r0_2 r2_4 r4_6 w6.1 (G.rsymm _ _ r1_7) r1_8 (G.rsymm _ _ r0_8))
                                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                          · exact Or.inl (cyc7 0 2 3 1 7 6 8 (by decide) r0_2 w2.1 (G.rsymm _ _ r1_3) r1_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r0_8))
                                          · exact Or.inr (cyc7 1 3 7 8 4 2 5 (by decide) b1_3 b3_7 b7_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b2_4) b2_5 (G.bsymm _ _ b1_5))
                                    · exact Or.inr (cyc7 1 5 2 3 4 8 7 (by decide) b1_5 (G.bsymm _ _ b2_5) w2.2 b3_4 b4_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b1_7))
                                  · exact Or.inr (cyc7 0 1 5 2 3 4 8 (by decide) w0.2 b1_5 (G.bsymm _ _ b2_5) w2.2 b3_4 b4_8 (G.bsymm _ _ b0_8))
                                · exact Or.inr (cyc7 2 3 4 5 8 7 6 (by decide) w2.2 b3_4 w4.2 b5_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6))
                            · exact Or.inr (cyc7 2 3 7 6 8 4 5 (by decide) w2.2 b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b4_8) w4.2 (G.bsymm _ _ b2_5))
                      · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                        · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                            · exact Or.inl (cyc7 0 1 6 7 8 3 2 (by decide) w0.1 r1_6 w6.1 r7_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                · exact Or.inl (cyc7 0 1 3 2 8 6 7 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r0_7))
                                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                  · exact Or.inl (cyc7 0 1 6 4 5 8 2 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) w4.1 r5_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                    · exact Or.inl (cyc7 0 1 6 4 7 8 2 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) r4_7 r7_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                                        · exact Or.inl (cyc7 0 1 2 8 7 6 4 (by decide) w0.1 r1_2 r2_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                                        · exact Or.inr (cyc7 1 2 3 7 4 5 8 (by decide) b1_2 w2.2 b3_7 (G.bsymm _ _ b4_7) w4.2 b5_8 (G.bsymm _ _ b1_8))
                                      · exact Or.inr (cyc7 0 1 5 2 3 7 4 (by decide) w0.2 b1_5 (G.bsymm _ _ b2_5) w2.2 b3_7 (G.bsymm _ _ b4_7) (G.bsymm _ _ b0_4))
                              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                  · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                    · exact Or.inl (cyc7 0 1 6 4 5 8 7 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) w4.1 r5_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r0_7))
                                    · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                      · exact Or.inl (cyc7 0 1 7 8 6 4 2 (by decide) w0.1 r1_7 r7_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r4_6) (G.rsymm _ _ r2_4) (G.rsymm _ _ r0_2))
                                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                                          · exact Or.inl (cyc7 0 1 6 8 7 2 3 (by decide) w0.1 r1_6 r6_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r2_7) w2.1 (G.rsymm _ _ r0_3))
                                          · exact Or.inr (cyc7 1 5 4 2 7 3 8 (by decide) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4) b2_7 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b1_8))
                                        · exact Or.inr (cyc7 0 1 5 4 2 8 3 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4) b2_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ b0_3))
                                  · exact Or.inr (cyc7 1 7 3 4 5 2 8 (by decide) b1_7 (G.bsymm _ _ b3_7) b3_4 w4.2 (G.bsymm _ _ b2_5) b2_8 (G.bsymm _ _ b1_8))
                                · exact Or.inr (cyc7 0 1 5 2 8 3 4 (by decide) w0.2 b1_5 (G.bsymm _ _ b2_5) b2_8 (G.bsymm _ _ b3_8) b3_4 (G.bsymm _ _ b0_4))
                          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                              · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                · exact Or.inl (cyc7 0 1 6 3 2 4 5 (by decide) w0.1 r1_6 (G.rsymm _ _ r3_6) (G.rsymm _ _ w2.1) r2_4 w4.1 (G.rsymm _ _ r0_5))
                                · exact Or.inr (cyc7 1 5 2 3 6 7 8 (by decide) b1_5 (G.bsymm _ _ b2_5) w2.2 b3_6 w6.2 b7_8 (G.bsymm _ _ b1_8))
                              · exact Or.inr (cyc7 0 1 8 7 3 2 5 (by decide) w0.2 b1_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) b2_5 (G.bsymm _ _ b0_5))
                            · exact Or.inr (cyc7 1 5 2 4 3 7 8 (by decide) b1_5 (G.bsymm _ _ b2_5) b2_4 (G.bsymm _ _ b3_4) b3_7 b7_8 (G.bsymm _ _ b1_8))
                        · exact Or.inr (cyc7 1 5 2 3 7 6 8 (by decide) b1_5 (G.bsymm _ _ b2_5) w2.2 b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b1_8))
                  · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                    · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                      · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                        · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                          · exact Or.inl (cyc7 0 2 4 5 8 7 6 (by decide) r0_2 r2_4 w4.1 r5_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                          · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                            · exact Or.inl (cyc7 0 2 8 7 6 4 5 (by decide) r0_2 r2_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r0_5))
                            · exact Or.inr (cyc7 1 5 8 2 3 7 6 (by decide) b1_5 b5_8 (G.bsymm _ _ b2_8) w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b1_6))
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                            · exact Or.inl (cyc7 0 2 3 8 4 6 7 (by decide) r0_2 w2.1 r3_8 (G.rsymm _ _ r4_8) r4_6 w6.1 (G.rsymm _ _ r0_7))
                            · exact Or.inr (cyc7 1 5 4 3 8 7 6 (by decide) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b1_6))
                          · exact Or.inr (cyc7 1 5 3 4 8 7 6 (by decide) b1_5 (G.bsymm _ _ b3_5) b3_4 b4_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b1_6))
                      · exact Or.inr (cyc7 0 1 6 7 3 4 5 (by decide) w0.2 b1_6 w6.2 (G.bsymm _ _ b3_7) b3_4 w4.2 (G.bsymm _ _ b0_5))
                    · exact Or.inr (cyc7 1 5 4 2 3 7 6 (by decide) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4) w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b1_6))
                · exact Or.inr (cyc7 0 1 5 4 3 7 6 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
              · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                · exact Or.inl (cyc7 0 1 7 6 4 5 2 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                    · exact Or.inl (cyc7 0 1 6 4 5 3 2 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r3_5) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                      · exact Or.inl (cyc7 0 1 6 7 4 5 2 (by decide) w0.1 r1_6 w6.1 (G.rsymm _ _ r4_7) w4.1 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                      · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                        · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                          · exact Or.inl (cyc7 0 1 6 4 2 5 8 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r2_4) r2_5 r5_8 (G.rsymm _ _ r0_8))
                          · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                            · exact Or.inl (cyc7 0 1 6 4 5 2 8 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r2_5) r2_8 (G.rsymm _ _ r0_8))
                            · exact Or.inr (cyc7 0 1 5 8 2 3 7 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b2_8) w2.2 b3_7 (G.bsymm _ _ b0_7))
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                            · exact Or.inl (cyc7 0 1 6 4 8 3 2 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                            · exact Or.inr (cyc7 0 1 5 4 7 3 8 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b0_8))
                          · exact Or.inr (cyc7 0 1 5 3 7 4 8 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) b3_7 (G.bsymm _ _ b4_7) b4_8 (G.bsymm _ _ b0_8))
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                    · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                      · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                        · exact Or.inl (cyc7 0 2 3 4 6 7 8 (by decide) r0_2 w2.1 r3_4 r4_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                        · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                            · exact Or.inl (cyc7 0 2 3 5 4 6 8 (by decide) r0_2 w2.1 r3_5 (G.rsymm _ _ w4.1) r4_6 r6_8 (G.rsymm _ _ r0_8))
                            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                              · exact Or.inl (cyc7 0 1 2 3 4 6 8 (by decide) w0.1 r1_2 w2.1 r3_4 r4_6 r6_8 (G.rsymm _ _ r0_8))
                              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                · exact Or.inl (cyc7 0 2 3 4 7 6 8 (by decide) r0_2 w2.1 r3_4 r4_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r0_8))
                                · exact Or.inr (cyc7 0 1 2 3 5 4 7 (by decide) w0.2 b1_2 w2.2 b3_5 (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ b0_7))
                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                · exact Or.inl (cyc7 0 1 3 2 4 5 8 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_4 w4.1 r5_8 (G.rsymm _ _ r0_8))
                                · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                  · exact Or.inl (cyc7 0 6 4 3 2 5 8 (by decide) r0_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_5 r5_8 (G.rsymm _ _ r0_8))
                                  · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                    · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                      · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                                        · exact Or.inl (cyc7 0 1 4 2 3 5 8 (by decide) w0.1 r1_4 (G.rsymm _ _ r2_4) w2.1 r3_5 r5_8 (G.rsymm _ _ r0_8))
                                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                                          · exact Or.inl (cyc7 0 2 3 4 6 5 8 (by decide) r0_2 w2.1 r3_4 r4_6 (G.rsymm _ _ r5_6) r5_8 (G.rsymm _ _ r0_8))
                                          · exact Or.inr (cyc7 0 1 4 5 6 8 7 (by decide) w0.2 b1_4 w4.2 b5_6 b6_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b0_7))
                                      · exact Or.inr (cyc7 0 1 5 3 7 8 6 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) b3_7 b7_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
                                    · exact Or.inr (cyc7 0 1 3 2 8 6 7 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b0_7))
                              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                    · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                      · exact Or.inl (cyc7 0 1 3 2 5 4 8 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r0_8))
                                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                                        · exact Or.inl (cyc7 0 5 2 3 6 4 8 (by decide) r0_5 (G.rsymm _ _ r2_5) w2.1 r3_6 (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r0_8))
                                        · exact Or.inr (cyc7 0 1 3 7 6 8 5 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b0_5))
                                    · exact Or.inr (cyc7 0 1 5 8 6 3 7 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b3_6) b3_7 (G.bsymm _ _ b0_7))
                                  · exact Or.inr (cyc7 0 1 5 8 2 3 7 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b2_8) w2.2 b3_7 (G.bsymm _ _ b0_7))
                                · exact Or.inr (cyc7 0 1 6 7 8 5 4 (by decide) w0.2 b1_6 w6.2 b7_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                            · exact Or.inr (cyc7 0 1 5 4 8 6 7 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b0_7))
                      · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                        · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · exact Or.inl (cyc7 2 3 8 7 6 4 5 (by decide) w2.1 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r2_5))
                            · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                · exact Or.inl (cyc7 2 3 4 5 7 6 8 (by decide) w2.1 r3_4 w4.1 r5_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r2_8))
                                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                  · exact Or.inl (cyc7 0 1 8 3 4 5 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r3_8) r3_4 w4.1 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                    · exact Or.inl (cyc7 0 2 5 4 3 8 6 (by decide) r0_2 r2_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) r3_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r0_6))
                                    · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                          · exact Or.inl (cyc7 0 2 5 3 8 6 4 (by decide) r0_2 r2_5 (G.rsymm _ _ r3_5) r3_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                                          · exact Or.inr (cyc7 0 4 5 1 6 7 8 (by decide) b0_4 w4.2 (G.bsymm _ _ b1_5) b1_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                                        · exact Or.inr (cyc7 0 6 1 5 3 7 8 (by decide) b0_6 (G.bsymm _ _ b1_6) b1_5 (G.bsymm _ _ b3_5) b3_7 b7_8 (G.bsymm _ _ b0_8))
                                      · exact Or.inr (cyc7 0 1 5 4 8 7 6 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                              · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                  · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                    · exact Or.inl (cyc7 0 1 8 2 3 5 4 (by decide) w0.1 r1_8 (G.rsymm _ _ r2_8) w2.1 r3_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                    · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                        · exact Or.inl (cyc7 0 2 3 5 7 6 4 (by decide) r0_2 w2.1 r3_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                          · exact Or.inl (cyc7 0 1 3 5 2 6 4 (by decide) w0.1 r1_3 r3_5 (G.rsymm _ _ r2_5) r2_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                                              · exact Or.inl (cyc7 0 2 6 4 8 3 5 (by decide) r0_2 r2_6 (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r3_8) r3_5 (G.rsymm _ _ r0_5))
                                              · exact Or.inr (cyc7 0 5 1 3 7 6 8 (by decide) b0_5 (G.bsymm _ _ b1_5) b1_3 b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b0_8))
                                            · exact Or.inr (cyc7 0 1 3 7 5 4 8 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b0_8))
                                      · exact Or.inr (cyc7 0 1 6 2 3 7 8 (by decide) w0.2 b1_6 (G.bsymm _ _ b2_6) w2.2 b3_7 b7_8 (G.bsymm _ _ b0_8))
                                  · exact Or.inr (cyc7 0 4 5 1 6 7 8 (by decide) b0_4 w4.2 (G.bsymm _ _ b1_5) b1_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                                · exact Or.inr (cyc7 0 1 5 3 7 6 8 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b0_8))
                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                            · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                · exact Or.inl (cyc7 0 1 8 4 3 5 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r3_4) r3_5 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                  · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                    · exact Or.inl (cyc7 2 3 5 4 6 7 8 (by decide) w2.1 r3_5 (G.rsymm _ _ w4.1) r4_6 w6.1 r7_8 (G.rsymm _ _ r2_8))
                                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                        · exact Or.inl (cyc7 0 2 3 5 7 6 4 (by decide) r0_2 w2.1 r3_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                                        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                            · exact Or.inl (cyc7 0 1 3 5 2 6 4 (by decide) w0.1 r1_3 r3_5 (G.rsymm _ _ r2_5) r2_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                                              · exact Or.inl (cyc7 0 2 8 4 6 3 5 (by decide) r0_2 r2_8 (G.rsymm _ _ r4_8) r4_6 (G.rsymm _ _ r3_6) r3_5 (G.rsymm _ _ r0_5))
                                              · exact Or.inr (cyc7 0 5 1 6 7 3 8 (by decide) b0_5 (G.bsymm _ _ b1_5) b1_6 w6.2 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b0_8))
                                          · exact Or.inr (cyc7 0 1 5 7 6 3 8 (by decide) w0.2 b1_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b3_6) b3_8 (G.bsymm _ _ b0_8))
                                      · exact Or.inr (cyc7 0 4 5 1 6 7 8 (by decide) b0_4 w4.2 (G.bsymm _ _ b1_5) b1_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                                  · exact Or.inr (cyc7 0 1 7 6 2 3 8 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) w2.2 b3_8 (G.bsymm _ _ b0_8))
                              · exact Or.inr (cyc7 0 7 6 1 5 3 8 (by decide) b0_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b1_6) b1_5 (G.bsymm _ _ b3_5) b3_8 (G.bsymm _ _ b0_8))
                            · exact Or.inr (cyc7 0 1 5 4 8 3 7 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b3_8) b3_7 (G.bsymm _ _ b0_7))
                        · exact Or.inr (cyc7 0 1 6 7 3 2 8 (by decide) w0.2 b1_6 w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b0_8))
                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                        · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · exact Or.inl (cyc7 0 2 4 5 8 7 6 (by decide) r0_2 r2_4 w4.1 r5_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                              · exact Or.inl (cyc7 0 2 3 8 5 4 6 (by decide) r0_2 w2.1 r3_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r0_6))
                              · exact Or.inr (cyc7 0 1 5 4 3 8 7 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b0_7))
                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                            · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                              · exact Or.inl (cyc7 0 1 8 4 2 7 6 (by decide) w0.1 r1_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r2_4) r2_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                              · exact Or.inr (cyc7 0 1 8 5 4 3 7 (by decide) w0.2 b1_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) b3_7 (G.bsymm _ _ b0_7))
                            · exact Or.inr (cyc7 0 1 5 8 4 3 7 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b3_4) b3_7 (G.bsymm _ _ b0_7))
                        · exact Or.inr (cyc7 0 1 5 4 3 2 7 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ b0_7))
                      · exact Or.inr (cyc7 0 1 5 4 3 7 6 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
              · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                    · exact Or.inl (cyc7 0 1 4 5 6 3 2 (by decide) w0.1 r1_4 w4.1 r5_6 (G.rsymm _ _ r3_6) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                        · exact Or.inl (cyc7 0 1 6 3 2 4 5 (by decide) w0.1 r1_6 (G.rsymm _ _ r3_6) (G.rsymm _ _ w2.1) r2_4 w4.1 (G.rsymm _ _ r0_5))
                        · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                            · exact Or.inl (cyc7 0 1 6 4 2 3 8 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r2_4) w2.1 r3_8 (G.rsymm _ _ r0_8))
                            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                              · exact Or.inl (cyc7 0 1 6 7 8 3 2 (by decide) w0.1 r1_6 w6.1 r7_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                              · exact Or.inr (cyc7 0 1 5 2 3 7 8 (by decide) w0.2 b1_5 (G.bsymm _ _ b2_5) w2.2 b3_7 b7_8 (G.bsymm _ _ b0_8))
                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                            · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                              · exact Or.inl (cyc7 0 2 3 6 4 1 8 (by decide) r0_2 w2.1 r3_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r1_4) r1_8 (G.rsymm _ _ r0_8))
                              · exact Or.inr (cyc7 0 1 8 3 7 6 5 (by decide) w0.2 b1_8 (G.bsymm _ _ b3_8) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b5_6) (G.bsymm _ _ b0_5))
                            · exact Or.inr (cyc7 0 1 5 6 7 3 8 (by decide) w0.2 b1_5 b5_6 w6.2 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b0_8))
                      · exact Or.inr (cyc7 0 1 6 5 2 3 7 (by decide) w0.2 b1_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ b2_5) w2.2 b3_7 (G.bsymm _ _ b0_7))
                  · exact Or.inr (cyc7 0 1 4 5 2 3 7 (by decide) w0.2 b1_4 w4.2 (G.bsymm _ _ b2_5) w2.2 b3_7 (G.bsymm _ _ b0_7))
                · exact Or.inr (cyc7 0 1 5 2 3 6 7 (by decide) w0.2 b1_5 (G.bsymm _ _ b2_5) w2.2 b3_6 w6.2 (G.bsymm _ _ b0_7))
            · exact Or.inr (cyc7 0 1 5 4 2 3 7 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4) w2.2 b3_7 (G.bsymm _ _ b0_7))
    · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r1_5|b1_5
      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r3_7|b3_7
        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
          · exact Or.inl (cyc7 0 1 5 4 7 3 2 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
            · exact Or.inl (cyc7 0 1 5 6 7 3 2 (by decide) w0.1 r1_5 r5_6 w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
              · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                · exact Or.inl (cyc7 0 1 5 4 3 7 6 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                  · exact Or.inl (cyc7 0 1 5 2 3 7 6 (by decide) w0.1 r1_5 (G.rsymm _ _ r2_5) w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                  · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                      · exact Or.inl (cyc7 0 2 3 7 1 5 4 (by decide) r0_2 w2.1 r3_7 (G.rsymm _ _ r1_7) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                          · exact Or.inl (cyc7 0 2 1 5 3 7 6 (by decide) r0_2 (G.rsymm _ _ r1_2) r1_5 (G.rsymm _ _ r3_5) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                              · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                · exact Or.inl (cyc7 0 1 3 7 6 8 2 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                                · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                  · exact Or.inl (cyc7 0 1 2 8 3 7 6 (by decide) w0.1 r1_2 r2_8 (G.rsymm _ _ r3_8) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                  · exact Or.inr (cyc7 2 3 8 6 7 4 5 (by decide) w2.2 b3_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b4_7) w4.2 (G.bsymm _ _ b2_5))
                              · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                  · exact Or.inl (cyc7 0 1 2 3 7 8 6 (by decide) w0.1 r1_2 w2.1 r3_7 r7_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r0_6))
                                  · exact Or.inr (cyc7 2 3 5 4 7 6 8 (by decide) w2.2 b3_5 (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b2_8))
                                · exact Or.inr (cyc7 2 3 4 5 6 7 8 (by decide) w2.2 b3_4 w4.2 b5_6 w6.2 b7_8 (G.bsymm _ _ b2_8))
                            · exact Or.inr (cyc7 0 1 3 2 5 6 4 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_5 b5_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                        · exact Or.inr (cyc7 0 1 2 5 6 7 4 (by decide) w0.2 b1_2 b2_5 b5_6 w6.2 (G.bsymm _ _ b4_7) (G.bsymm _ _ b0_4))
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                            · exact Or.inl (cyc7 0 2 3 1 5 7 6 (by decide) r0_2 w2.1 (G.rsymm _ _ r1_3) r1_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                              · exact Or.inl (cyc7 0 4 5 1 3 7 6 (by decide) r0_4 w4.1 (G.rsymm _ _ r1_5) r1_3 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                              · exact Or.inr (cyc7 0 1 7 5 2 3 4 (by decide) w0.2 b1_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ b2_5) w2.2 b3_4 (G.bsymm _ _ b0_4))
                          · exact Or.inr (cyc7 1 2 3 4 5 6 7 (by decide) b1_2 w2.2 b3_4 w4.2 b5_6 w6.2 (G.bsymm _ _ b1_7))
                        · exact Or.inr (cyc7 1 3 2 5 4 6 7 (by decide) b1_3 (G.bsymm _ _ w2.2) b2_5 (G.bsymm _ _ w4.2) b4_6 w6.2 (G.bsymm _ _ b1_7))
                      · exact Or.inr (cyc7 0 1 7 4 5 2 3 (by decide) w0.2 b1_7 (G.bsymm _ _ b4_7) w4.2 (G.bsymm _ _ b2_5) w2.2 (G.bsymm _ _ b0_3))
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                    · exact Or.inl (cyc7 0 1 5 4 3 7 2 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) r3_7 (G.rsymm _ _ r2_7) (G.rsymm _ _ r0_2))
                    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                      · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                        · exact Or.inl (cyc7 0 2 7 3 1 5 4 (by decide) r0_2 r2_7 (G.rsymm _ _ r3_7) (G.rsymm _ _ r1_3) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                        · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                            · exact Or.inl (cyc7 0 1 5 8 6 7 2 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r2_7) (G.rsymm _ _ r0_2))
                            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                              · exact Or.inl (cyc7 0 1 5 8 7 3 2 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                              · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                  · exact Or.inl (cyc7 0 1 5 8 3 7 2 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r3_8) r3_7 (G.rsymm _ _ r2_7) (G.rsymm _ _ r0_2))
                                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                    · exact Or.inl (cyc7 0 1 5 8 2 3 7 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r2_8) w2.1 r3_7 (G.rsymm _ _ r0_7))
                                    · exact Or.inr (cyc7 0 6 5 4 3 8 7 (by decide) b0_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b0_7))
                                · exact Or.inr (cyc7 0 4 3 2 8 7 6 (by decide) b0_4 (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                          · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                              · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                · exact Or.inl (cyc7 0 1 3 7 6 8 2 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                  · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                    · exact Or.inl (cyc7 1 3 7 2 5 4 8 (by decide) r1_3 r3_7 (G.rsymm _ _ r2_7) r2_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r1_8))
                                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                                        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                                          · exact Or.inl (cyc7 0 3 7 1 8 2 5 (by decide) r0_3 r3_7 (G.rsymm _ _ r1_7) r1_8 (G.rsymm _ _ r2_8) r2_5 (G.rsymm _ _ r0_5))
                                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                            · exact Or.inl (cyc7 0 1 5 2 6 7 3 (by decide) w0.1 r1_5 (G.rsymm _ _ r2_5) r2_6 w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ r0_3))
                                            · exact Or.inr (cyc7 0 4 3 2 6 8 5 (by decide) b0_4 (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_6 b6_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b0_5))
                                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                            · exact Or.inl (cyc7 0 1 5 3 7 8 2 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) r3_7 r7_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                                            · exact Or.inr (cyc7 0 3 4 5 8 7 6 (by decide) b0_3 b3_4 w4.2 b5_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                          · exact Or.inr (cyc7 0 3 5 8 4 7 6 (by decide) b0_3 b3_5 b5_8 (G.bsymm _ _ b4_8) b4_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                      · exact Or.inr (cyc7 0 1 7 4 5 8 6 (by decide) w0.2 b1_7 (G.bsymm _ _ b4_7) w4.2 b5_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
                                  · exact Or.inr (cyc7 0 4 3 2 5 8 6 (by decide) b0_4 (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_5 b5_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
                              · exact Or.inr (cyc7 0 4 3 2 8 5 6 (by decide) b0_4 (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b5_8) b5_6 (G.bsymm _ _ b0_6))
                            · exact Or.inr (cyc7 0 1 8 5 4 7 6 (by decide) w0.2 b1_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                      · exact Or.inr (cyc7 0 1 2 3 4 5 6 (by decide) w0.2 b1_2 w2.2 b3_4 w4.2 b5_6 (G.bsymm _ _ b0_6))
                  · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                      · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                        · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                          · exact Or.inl (cyc7 0 1 5 8 7 3 2 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                            · exact Or.inl (cyc7 0 1 5 8 6 7 3 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ r0_3))
                            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                              · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                · exact Or.inl (cyc7 0 1 2 4 5 8 3 (by decide) w0.1 r1_2 r2_4 w4.1 r5_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ r0_3))
                                · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                                  · exact Or.inl (cyc7 0 1 4 5 8 3 2 (by decide) w0.1 r1_4 w4.1 r5_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                                  · exact Or.inr (cyc7 0 1 4 2 7 8 6 (by decide) w0.2 b1_4 (G.bsymm _ _ b2_4) b2_7 b7_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
                              · exact Or.inr (cyc7 2 3 8 6 5 4 7 (by decide) w2.2 b3_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b5_6) (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ b2_7))
                        · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                            · exact Or.inl (cyc7 0 1 5 4 8 3 2 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                            · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                              · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                · exact Or.inl (cyc7 0 1 8 6 7 3 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                    · exact Or.inl (cyc7 0 1 5 3 7 6 2 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) (G.rsymm _ _ r0_2))
                                    · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                        · exact Or.inl (cyc7 0 1 2 4 5 3 8 (by decide) w0.1 r1_2 r2_4 w4.1 (G.rsymm _ _ r3_5) r3_8 (G.rsymm _ _ r0_8))
                                        · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                            · exact Or.inl (cyc7 0 2 1 7 3 5 4 (by decide) r0_2 (G.rsymm _ _ r1_2) r1_7 (G.rsymm _ _ r3_7) r3_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                              · exact Or.inl (cyc7 0 2 1 5 7 3 8 (by decide) r0_2 (G.rsymm _ _ r1_2) r1_5 r5_7 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r0_8))
                                              · exact Or.inr (cyc7 0 4 2 7 5 8 6 (by decide) b0_4 (G.bsymm _ _ b2_4) b2_7 (G.bsymm _ _ b5_7) b5_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
                                          · exact Or.inr (cyc7 0 1 7 2 4 5 6 (by decide) w0.2 b1_7 (G.bsymm _ _ b2_7) b2_4 w4.2 b5_6 (G.bsymm _ _ b0_6))
                                      · exact Or.inr (cyc7 0 6 2 7 4 5 8 (by decide) b0_6 (G.bsymm _ _ b2_6) b2_7 (G.bsymm _ _ b4_7) w4.2 b5_8 (G.bsymm _ _ b0_8))
                                  · exact Or.inr (cyc7 2 3 5 4 8 6 7 (by decide) w2.2 b3_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b2_7))
                              · exact Or.inr (cyc7 0 1 8 5 4 7 6 (by decide) w0.2 b1_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                          · exact Or.inr (cyc7 2 3 8 5 4 6 7 (by decide) w2.2 b3_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) b4_6 w6.2 (G.bsymm _ _ b2_7))
                      · exact Or.inr (cyc7 0 3 2 7 4 5 6 (by decide) b0_3 (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ b4_7) w4.2 b5_6 (G.bsymm _ _ b0_6))
                    · exact Or.inr (cyc7 0 1 2 7 4 5 6 (by decide) w0.2 b1_2 b2_7 (G.bsymm _ _ b4_7) w4.2 b5_6 (G.bsymm _ _ b0_6))
                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                    · exact Or.inl (cyc7 0 1 5 4 2 3 7 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4) w2.1 r3_7 (G.rsymm _ _ r0_7))
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                          · exact Or.inl (cyc7 0 1 5 3 7 6 2 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) (G.rsymm _ _ r0_2))
                          · exact Or.inr (cyc7 0 1 3 2 6 4 7 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b4_6) b4_7 (G.bsymm _ _ b0_7))
                        · exact Or.inr (cyc7 0 1 3 5 4 6 7 (by decide) w0.2 b1_3 b3_5 (G.bsymm _ _ w4.2) b4_6 w6.2 (G.bsymm _ _ b0_7))
                      · exact Or.inr (cyc7 0 1 3 2 5 4 6 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_5 (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b0_6))
                  · exact Or.inr (cyc7 0 1 3 2 4 5 6 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_4 w4.2 b5_6 (G.bsymm _ _ b0_6))
        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
              · exact Or.inl (cyc7 0 1 5 7 6 3 2 (by decide) w0.1 r1_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r3_6) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                · exact Or.inl (cyc7 0 2 3 6 1 5 4 (by decide) r0_2 w2.1 r3_6 (G.rsymm _ _ r1_6) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                    · exact Or.inl (cyc7 0 1 2 3 6 7 4 (by decide) w0.1 r1_2 w2.1 r3_6 w6.1 (G.rsymm _ _ r4_7) (G.rsymm _ _ r0_4))
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                        · exact Or.inl (cyc7 0 1 2 3 6 5 4 (by decide) w0.1 r1_2 w2.1 r3_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                        · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                          · exact Or.inl (cyc7 0 3 6 7 1 5 4 (by decide) r0_3 r3_6 w6.1 (G.rsymm _ _ r1_7) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                            · exact Or.inl (cyc7 0 3 6 2 1 5 4 (by decide) r0_3 r3_6 (G.rsymm _ _ r2_6) (G.rsymm _ _ r1_2) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                              · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                  · exact Or.inl (cyc7 0 1 3 6 8 5 4 (by decide) w0.1 r1_3 r3_6 r6_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                  · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                    · exact Or.inl (cyc7 0 1 3 2 8 5 4 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                    · exact Or.inr (cyc7 2 3 7 4 5 6 8 (by decide) w2.2 b3_7 (G.bsymm _ _ b4_7) w4.2 b5_6 b6_8 (G.bsymm _ _ b2_8))
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                  · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                    · exact Or.inl (cyc7 0 2 8 3 1 5 4 (by decide) r0_2 r2_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ r1_3) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                    · exact Or.inr (cyc7 1 6 2 3 8 5 7 (by decide) b1_6 (G.bsymm _ _ b2_6) w2.2 b3_8 (G.bsymm _ _ b5_8) b5_7 (G.bsymm _ _ b1_7))
                                  · exact Or.inr (cyc7 1 6 2 8 5 4 7 (by decide) b1_6 (G.bsymm _ _ b2_6) b2_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ b1_7))
                              · exact Or.inr (cyc7 1 3 2 6 4 5 7 (by decide) b1_3 (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b4_6) w4.2 b5_7 (G.bsymm _ _ b1_7))
                      · exact Or.inr (cyc7 0 1 6 4 5 7 3 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) w4.2 b5_7 (G.bsymm _ _ b3_7) (G.bsymm _ _ b0_3))
                  · exact Or.inr (cyc7 1 2 3 7 5 4 6 (by decide) b1_2 w2.2 b3_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b1_6))
            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                · exact Or.inl (cyc7 0 2 6 7 1 5 4 (by decide) r0_2 r2_6 w6.1 (G.rsymm _ _ r1_7) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                  · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                    · exact Or.inl (cyc7 0 1 7 6 8 5 4 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                    · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                        · exact Or.inl (cyc7 0 1 7 4 5 8 2 (by decide) w0.1 r1_7 (G.rsymm _ _ r4_7) w4.1 r5_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                          · exact Or.inl (cyc7 0 1 3 2 8 5 4 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                          · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                              · exact Or.inl (cyc7 0 2 8 7 1 5 4 (by decide) r0_2 r2_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r1_7) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                                  · exact Or.inl (cyc7 0 1 7 2 8 5 4 (by decide) w0.1 r1_7 (G.rsymm _ _ r2_7) r2_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                  · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                      · exact Or.inl (cyc7 0 1 5 4 3 2 8 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r0_8))
                                      · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                        · exact Or.inl (cyc7 0 2 8 5 1 7 6 (by decide) r0_2 r2_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r1_5) r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                        · exact Or.inr (cyc7 0 1 3 2 7 4 6 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ b4_7) b4_6 (G.bsymm _ _ b0_6))
                                    · exact Or.inr (cyc7 1 3 2 6 4 7 8 (by decide) b1_3 (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b4_6) b4_7 b7_8 (G.bsymm _ _ b1_8))
                                · exact Or.inr (cyc7 0 1 3 2 6 7 8 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                            · exact Or.inr (cyc7 0 1 3 2 6 4 5 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b0_5))
                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                        · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                          · exact Or.inl (cyc7 0 1 7 5 8 3 2 (by decide) w0.1 r1_7 (G.rsymm _ _ r5_7) r5_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                            · exact Or.inl (cyc7 0 2 3 1 7 5 4 (by decide) r0_2 w2.1 (G.rsymm _ _ r1_3) r1_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                              · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                  · exact Or.inl (cyc7 0 1 7 5 4 3 2 (by decide) w0.1 r1_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                                  · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                      · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                          · exact Or.inl (cyc7 0 2 4 1 7 5 8 (by decide) r0_2 r2_4 (G.rsymm _ _ r1_4) r1_7 (G.rsymm _ _ r5_7) r5_8 (G.rsymm _ _ r0_8))
                                          · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                            · exact Or.inl (cyc7 0 2 5 4 1 7 6 (by decide) r0_2 r2_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r1_4) r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                            · exact Or.inr (cyc7 0 1 3 4 2 8 6 (by decide) w0.2 b1_3 b3_4 (G.bsymm _ _ b2_4) b2_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
                                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                            · exact Or.inl (cyc7 0 2 1 7 8 5 4 (by decide) r0_2 (G.rsymm _ _ r1_2) r1_7 r7_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                            · exact Or.inr (cyc7 1 3 2 8 7 6 4 (by decide) b1_3 (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b1_4))
                                          · exact Or.inr (cyc7 1 2 8 3 7 6 4 (by decide) b1_2 b2_8 (G.bsymm _ _ b3_8) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b1_4))
                                      · exact Or.inr (cyc7 2 5 4 3 7 6 8 (by decide) b2_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b2_8))
                                    · exact Or.inr (cyc7 0 1 3 4 6 2 8 (by decide) w0.2 b1_3 b3_4 b4_6 (G.bsymm _ _ b2_6) b2_8 (G.bsymm _ _ b0_8))
                                · exact Or.inr (cyc7 0 1 3 2 8 6 7 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b0_7))
                              · exact Or.inr (cyc7 0 1 3 2 6 4 5 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b0_5))
                        · exact Or.inr (cyc7 2 3 7 5 4 6 8 (by decide) w2.2 b3_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) b4_6 b6_8 (G.bsymm _ _ b2_8))
                  · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                    · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                      · exact Or.inl (cyc7 0 2 8 7 1 5 4 (by decide) r0_2 r2_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r1_7) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                      · exact Or.inr (cyc7 2 3 7 6 4 5 8 (by decide) w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) w4.2 b5_8 (G.bsymm _ _ b2_8))
                    · exact Or.inr (cyc7 2 3 7 8 5 4 6 (by decide) w2.2 b3_7 b7_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b2_6))
              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                  · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                    · exact Or.inl (cyc7 0 1 5 4 8 3 2 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                        · exact Or.inl (cyc7 0 1 8 4 5 3 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r4_8) w4.1 (G.rsymm _ _ r3_5) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · exact Or.inl (cyc7 0 1 5 4 8 7 6 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                · exact Or.inl (cyc7 0 1 8 4 5 7 6 (by decide) w0.1 r1_8 (G.rsymm _ _ r4_8) w4.1 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                  · exact Or.inl (cyc7 0 1 5 4 8 2 6 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r2_8) r2_6 (G.rsymm _ _ r0_6))
                                  · exact Or.inr (cyc7 2 3 8 7 5 4 6 (by decide) w2.2 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b2_6))
                              · exact Or.inr (cyc7 2 3 5 4 6 7 8 (by decide) w2.2 b3_5 (G.bsymm _ _ w4.2) b4_6 w6.2 b7_8 (G.bsymm _ _ b2_8))
                          · exact Or.inr (cyc7 0 1 7 3 5 4 6 (by decide) w0.2 b1_7 (G.bsymm _ _ b3_7) b3_5 (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b0_6))
                      · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                            · exact Or.inl (cyc7 0 1 3 2 4 8 5 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_4 r4_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r0_5))
                            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                · exact Or.inl (cyc7 0 1 5 7 6 2 4 (by decide) w0.1 r1_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) r2_4 (G.rsymm _ _ r0_4))
                                · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                  · exact Or.inl (cyc7 0 1 5 7 6 8 4 (by decide) w0.1 r1_5 r5_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r0_4))
                                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                      · exact Or.inl (cyc7 0 1 6 7 4 8 5 (by decide) w0.1 r1_6 w6.1 (G.rsymm _ _ r4_7) r4_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r0_5))
                                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                          · exact Or.inl (cyc7 0 1 5 2 4 7 6 (by decide) w0.1 r1_5 (G.rsymm _ _ r2_5) r2_4 r4_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                            · exact Or.inl (cyc7 0 1 5 7 8 4 2 (by decide) w0.1 r1_5 r5_7 r7_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r2_4) (G.rsymm _ _ r0_2))
                                            · exact Or.inr (cyc7 0 1 7 8 3 2 6 (by decide) w0.2 b1_7 b7_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b0_6))
                                        · exact Or.inr (cyc7 1 3 2 5 4 6 7 (by decide) b1_3 (G.bsymm _ _ w2.2) b2_5 (G.bsymm _ _ w4.2) b4_6 w6.2 (G.bsymm _ _ b1_7))
                                    · exact Or.inr (cyc7 1 7 4 6 2 3 8 (by decide) b1_7 (G.bsymm _ _ b4_7) b4_6 (G.bsymm _ _ b2_6) w2.2 b3_8 (G.bsymm _ _ b1_8))
                              · exact Or.inr (cyc7 1 7 5 4 6 3 8 (by decide) b1_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b3_6) b3_8 (G.bsymm _ _ b1_8))
                          · exact Or.inr (cyc7 1 7 6 4 2 3 8 (by decide) b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b2_4) w2.2 b3_8 (G.bsymm _ _ b1_8))
                        · exact Or.inr (cyc7 1 7 3 6 4 5 8 (by decide) b1_7 (G.bsymm _ _ b3_7) b3_6 (G.bsymm _ _ b4_6) w4.2 b5_8 (G.bsymm _ _ b1_8))
                  · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                      · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                        · exact Or.inl (cyc7 0 2 3 8 1 5 4 (by decide) r0_2 w2.1 r3_8 (G.rsymm _ _ r1_8) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                            · exact Or.inl (cyc7 0 2 3 4 5 1 8 (by decide) r0_2 w2.1 r3_4 w4.1 (G.rsymm _ _ r1_5) r1_8 (G.rsymm _ _ r0_8))
                            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                · exact Or.inl (cyc7 0 2 1 5 4 7 6 (by decide) r0_2 (G.rsymm _ _ r1_2) r1_5 (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                                  · exact Or.inl (cyc7 0 4 5 1 2 7 6 (by decide) r0_4 w4.1 (G.rsymm _ _ r1_5) r1_2 r2_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                    · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                      · exact Or.inl (cyc7 0 2 5 1 8 7 6 (by decide) r0_2 r2_5 (G.rsymm _ _ r1_5) r1_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                          · exact Or.inl (cyc7 0 2 1 6 7 5 4 (by decide) r0_2 (G.rsymm _ _ r1_2) r1_6 w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                            · exact Or.inl (cyc7 0 4 5 2 1 6 8 (by decide) r0_4 w4.1 (G.rsymm _ _ r2_5) (G.rsymm _ _ r1_2) r1_6 r6_8 (G.rsymm _ _ r0_8))
                                            · exact Or.inr (cyc7 2 3 6 8 4 5 7 (by decide) w2.2 b3_6 b6_8 (G.bsymm _ _ b4_8) w4.2 b5_7 (G.bsymm _ _ b2_7))
                                        · exact Or.inr (cyc7 1 6 4 8 3 2 7 (by decide) b1_6 (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ b1_7))
                                    · exact Or.inr (cyc7 2 5 4 8 3 6 7 (by decide) b2_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b3_8) b3_6 w6.2 (G.bsymm _ _ b2_7))
                              · exact Or.inr (cyc7 0 1 7 3 8 4 6 (by decide) w0.2 b1_7 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b4_8) b4_6 (G.bsymm _ _ b0_6))
                          · exact Or.inr (cyc7 1 2 3 8 4 6 7 (by decide) b1_2 w2.2 b3_8 (G.bsymm _ _ b4_8) b4_6 w6.2 (G.bsymm _ _ b1_7))
                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                            · exact Or.inl (cyc7 0 1 2 6 7 4 5 (by decide) w0.1 r1_2 r2_6 w6.1 (G.rsymm _ _ r4_7) w4.1 (G.rsymm _ _ r0_5))
                            · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                · exact Or.inl (cyc7 0 1 2 6 7 5 4 (by decide) w0.1 r1_2 r2_6 w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                  · exact Or.inl (cyc7 0 3 2 6 1 5 4 (by decide) r0_3 (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r1_6) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                  · exact Or.inr (cyc7 1 6 3 7 5 4 8 (by decide) b1_6 (G.bsymm _ _ b3_6) b3_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b1_8))
                              · exact Or.inr (cyc7 0 1 8 4 6 7 3 (by decide) w0.2 b1_8 (G.bsymm _ _ b4_8) b4_6 w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ b0_3))
                          · exact Or.inr (cyc7 1 7 3 2 6 4 8 (by decide) b1_7 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b1_8))
                        · exact Or.inr (cyc7 1 2 3 7 6 4 8 (by decide) b1_2 w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b1_8))
                    · exact Or.inr (cyc7 0 1 7 3 6 4 8 (by decide) w0.2 b1_7 (G.bsymm _ _ b3_7) b3_6 (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b0_8))
                · exact Or.inr (cyc7 0 1 7 3 6 4 5 (by decide) w0.2 b1_7 (G.bsymm _ _ b3_7) b3_6 (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b0_5))
          · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
              · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                · exact Or.inl (cyc7 0 1 5 4 8 3 2 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                    · exact Or.inl (cyc7 1 2 3 8 6 7 5 (by decide) r1_2 w2.1 r3_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ r1_5))
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                      · exact Or.inl (cyc7 0 1 5 6 8 3 2 (by decide) w0.1 r1_5 r5_6 r6_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                        · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                          · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                            · exact Or.inl (cyc7 0 1 2 3 8 6 7 (by decide) w0.1 r1_2 w2.1 r3_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r0_7))
                            · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                              · exact Or.inl (cyc7 1 2 8 6 7 4 5 (by decide) r1_2 r2_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r4_7) w4.1 (G.rsymm _ _ r1_5))
                              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                    · exact Or.inl (cyc7 0 1 3 4 5 8 2 (by decide) w0.1 r1_3 r3_4 w4.1 r5_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                      · exact Or.inl (cyc7 0 1 5 8 3 2 6 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r0_6))
                                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                        · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                          · exact Or.inl (cyc7 0 1 7 6 8 3 2 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                                          · exact Or.inr (cyc7 0 1 7 3 4 5 6 (by decide) w0.2 b1_7 (G.bsymm _ _ b3_7) b3_4 w4.2 b5_6 (G.bsymm _ _ b0_6))
                                        · exact Or.inr (cyc7 0 4 3 2 5 6 7 (by decide) b0_4 (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_5 b5_6 w6.2 (G.bsymm _ _ b0_7))
                                  · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                                      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                        · exact Or.inl (cyc7 0 1 7 6 2 8 3 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) r2_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ r0_3))
                                        · exact Or.inr (cyc7 0 1 7 6 5 8 4 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b5_6) b5_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b0_4))
                                      · exact Or.inr (cyc7 0 3 7 6 5 8 4 (by decide) b0_3 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b5_6) b5_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b0_4))
                                    · exact Or.inr (cyc7 0 1 8 4 5 6 7 (by decide) w0.2 b1_8 (G.bsymm _ _ b4_8) w4.2 b5_6 w6.2 (G.bsymm _ _ b0_7))
                                · exact Or.inr (cyc7 0 4 5 6 2 3 7 (by decide) b0_4 w4.2 b5_6 (G.bsymm _ _ b2_6) w2.2 b3_7 (G.bsymm _ _ b0_7))
                          · exact Or.inr (cyc7 2 3 7 5 6 4 8 (by decide) w2.2 b3_7 (G.bsymm _ _ b5_7) b5_6 (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b2_8))
                        · exact Or.inr (cyc7 0 1 3 7 5 6 4 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ b5_7) b5_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                      · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                          · exact Or.inl (cyc7 1 2 3 8 7 4 5 (by decide) r1_2 w2.1 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r4_7) w4.1 (G.rsymm _ _ r1_5))
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                            · exact Or.inl (cyc7 0 1 3 8 7 5 2 (by decide) w0.1 r1_3 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r5_7) (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                              · exact Or.inl (cyc7 0 1 3 8 7 6 2 (by decide) w0.1 r1_3 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) (G.rsymm _ _ r0_2))
                              · exact Or.inr (cyc7 2 3 7 5 4 8 6 (by decide) w2.2 b3_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b2_6))
                        · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                              · exact Or.inl (cyc7 0 1 3 2 5 7 6 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                              · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                · exact Or.inl (cyc7 0 1 2 5 7 6 3 (by decide) w0.1 r1_2 r2_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r3_6) (G.rsymm _ _ r0_3))
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                  · exact Or.inl (cyc7 0 1 5 7 6 2 3 (by decide) w0.1 r1_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) w2.1 (G.rsymm _ _ r0_3))
                                  · exact Or.inr (cyc7 0 4 8 7 3 2 6 (by decide) b0_4 b4_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b0_6))
                            · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                · exact Or.inl (cyc7 0 1 6 7 4 5 2 (by decide) w0.1 r1_6 w6.1 (G.rsymm _ _ r4_7) w4.1 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                                    · exact Or.inl (cyc7 0 1 6 5 2 8 3 (by decide) w0.1 r1_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ r2_5) r2_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ r0_3))
                                    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                      · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                        · exact Or.inl (cyc7 0 2 3 8 1 6 7 (by decide) r0_2 w2.1 r3_8 (G.rsymm _ _ r1_8) r1_6 w6.1 (G.rsymm _ _ r0_7))
                                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                          · exact Or.inl (cyc7 0 1 5 4 2 8 3 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4) r2_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ r0_3))
                                          · exact Or.inr (cyc7 2 3 7 5 6 8 4 (by decide) w2.2 b3_7 (G.bsymm _ _ b5_7) b5_6 b6_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b2_4))
                                      · exact Or.inr (cyc7 0 1 8 6 5 7 4 (by decide) w0.2 b1_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b5_6) b5_7 (G.bsymm _ _ b4_7) (G.bsymm _ _ b0_4))
                                  · exact Or.inr (cyc7 2 3 7 5 4 6 8 (by decide) w2.2 b3_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) b4_6 b6_8 (G.bsymm _ _ b2_8))
                              · exact Or.inr (cyc7 0 1 6 8 7 5 4 (by decide) w0.2 b1_6 b6_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                          · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                · exact Or.inl (cyc7 1 3 8 5 2 7 6 (by decide) r1_3 r3_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r2_5) r2_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r1_6))
                                · exact Or.inr (cyc7 0 1 6 4 8 7 3 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b3_7) (G.bsymm _ _ b0_3))
                              · exact Or.inr (cyc7 0 3 7 6 8 5 4 (by decide) b0_3 b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                            · exact Or.inr (cyc7 0 3 2 7 6 8 4 (by decide) b0_3 (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b0_4))
                      · exact Or.inr (cyc7 2 3 7 6 8 4 5 (by decide) w2.2 b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b4_8) w4.2 (G.bsymm _ _ b2_5))
                    · exact Or.inr (cyc7 0 1 3 7 6 8 4 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b0_4))
              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                    · exact Or.inl (cyc7 0 2 3 4 5 1 8 (by decide) r0_2 w2.1 r3_4 w4.1 (G.rsymm _ _ r1_5) r1_8 (G.rsymm _ _ r0_8))
                    · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                      · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                        · exact Or.inl (cyc7 0 1 2 3 6 7 8 (by decide) w0.1 r1_2 w2.1 r3_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                          · exact Or.inl (cyc7 0 2 1 5 6 7 8 (by decide) r0_2 (G.rsymm _ _ r1_2) r1_5 r5_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                          · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                              · exact Or.inl (cyc7 0 2 4 5 1 7 8 (by decide) r0_2 r2_4 w4.1 (G.rsymm _ _ r1_5) r1_7 r7_8 (G.rsymm _ _ r0_8))
                              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                  · exact Or.inl (cyc7 0 2 6 7 8 1 5 (by decide) r0_2 r2_6 w6.1 r7_8 (G.rsymm _ _ r1_8) r1_5 (G.rsymm _ _ r0_5))
                                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                    · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                      · exact Or.inl (cyc7 0 2 1 7 8 4 5 (by decide) r0_2 (G.rsymm _ _ r1_2) r1_7 r7_8 (G.rsymm _ _ r4_8) w4.1 (G.rsymm _ _ r0_5))
                                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                        · exact Or.inl (cyc7 0 2 3 1 5 7 8 (by decide) r0_2 w2.1 (G.rsymm _ _ r1_3) r1_5 r5_7 r7_8 (G.rsymm _ _ r0_8))
                                        · exact Or.inr (cyc7 2 3 8 4 5 7 6 (by decide) w2.2 b3_8 (G.bsymm _ _ b4_8) w4.2 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6))
                                    · exact Or.inr (cyc7 0 1 3 2 6 5 4 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                                · exact Or.inr (cyc7 0 4 2 3 7 6 5 (by decide) b0_4 (G.bsymm _ _ b2_4) w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b5_6) (G.bsymm _ _ b0_5))
                            · exact Or.inr (cyc7 0 1 7 3 6 5 4 (by decide) w0.2 b1_7 (G.bsymm _ _ b3_7) b3_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                        · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                            · exact Or.inl (cyc7 0 1 6 7 4 5 2 (by decide) w0.1 r1_6 w6.1 (G.rsymm _ _ r4_7) w4.1 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                              · exact Or.inl (cyc7 0 2 5 7 6 1 8 (by decide) r0_2 r2_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r1_6) r1_8 (G.rsymm _ _ r0_8))
                              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                  · exact Or.inl (cyc7 0 1 3 2 5 4 8 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r0_8))
                                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                    · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                      · exact Or.inl (cyc7 0 7 6 2 3 1 8 (by decide) r0_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) w2.1 (G.rsymm _ _ r1_3) r1_8 (G.rsymm _ _ r0_8))
                                      · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                          · exact Or.inl (cyc7 0 1 3 6 2 5 8 (by decide) w0.1 r1_3 r3_6 (G.rsymm _ _ r2_6) r2_5 r5_8 (G.rsymm _ _ r0_8))
                                          · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                            · exact Or.inl (cyc7 0 6 1 3 2 5 8 (by decide) r0_6 (G.rsymm _ _ r1_6) r1_3 (G.rsymm _ _ w2.1) r2_5 r5_8 (G.rsymm _ _ r0_8))
                                            · exact Or.inr (cyc7 0 4 5 7 8 3 6 (by decide) b0_4 w4.2 b5_7 b7_8 (G.bsymm _ _ b3_8) b3_6 (G.bsymm _ _ b0_6))
                                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                                            · exact Or.inl (cyc7 0 6 5 2 3 1 8 (by decide) r0_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ r2_5) w2.1 (G.rsymm _ _ r1_3) r1_8 (G.rsymm _ _ r0_8))
                                            · exact Or.inr (cyc7 0 4 3 8 5 6 7 (by decide) b0_4 (G.bsymm _ _ b3_4) b3_8 (G.bsymm _ _ b5_8) b5_6 w6.2 (G.bsymm _ _ b0_7))
                                          · exact Or.inr (cyc7 0 4 3 8 5 7 6 (by decide) b0_4 (G.bsymm _ _ b3_4) b3_8 (G.bsymm _ _ b5_8) b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                    · exact Or.inr (cyc7 2 3 8 4 5 7 6 (by decide) w2.2 b3_8 (G.bsymm _ _ b4_8) w4.2 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6))
                                · exact Or.inr (cyc7 0 1 3 8 7 5 4 (by decide) w0.2 b1_3 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                          · exact Or.inr (cyc7 0 1 6 7 8 3 4 (by decide) w0.2 b1_6 w6.2 b7_8 (G.bsymm _ _ b3_8) b3_4 (G.bsymm _ _ b0_4))
                        · exact Or.inr (cyc7 2 3 8 7 6 4 5 (by decide) w2.2 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b2_5))
                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                      · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                        · exact Or.inl (cyc7 0 1 4 5 6 7 2 (by decide) w0.1 r1_4 w4.1 r5_6 w6.1 (G.rsymm _ _ r2_7) (G.rsymm _ _ r0_2))
                        · exact Or.inr (cyc7 0 1 4 6 7 3 8 (by decide) w0.2 b1_4 b4_6 w6.2 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b0_8))
                      · exact Or.inr (cyc7 0 4 5 6 7 3 8 (by decide) b0_4 w4.2 b5_6 w6.2 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b0_8))
                    · exact Or.inr (cyc7 0 4 6 7 2 3 8 (by decide) b0_4 b4_6 w6.2 (G.bsymm _ _ b2_7) w2.2 b3_8 (G.bsymm _ _ b0_8))
                · exact Or.inr (cyc7 0 1 8 3 7 6 4 (by decide) w0.2 b1_8 (G.bsymm _ _ b3_8) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
            · exact Or.inr (cyc7 0 1 2 3 7 6 4 (by decide) w0.2 b1_2 w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r3_7|b3_7
        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
            · exact Or.inl (cyc7 0 2 3 7 6 5 4 (by decide) r0_2 w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r5_6) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
              · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                · exact Or.inl (cyc7 0 2 3 7 8 5 4 (by decide) r0_2 w2.1 r3_7 r7_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                    · exact Or.inl (cyc7 0 2 3 6 7 8 4 (by decide) r0_2 w2.1 r3_6 w6.1 r7_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r0_4))
                    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                      · exact Or.inl (cyc7 0 1 2 3 7 8 4 (by decide) w0.1 r1_2 w2.1 r3_7 r7_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r0_4))
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                        · exact Or.inl (cyc7 0 2 3 7 8 4 5 (by decide) r0_2 w2.1 r3_7 r7_8 (G.rsymm _ _ r4_8) w4.1 (G.rsymm _ _ r0_5))
                        · exact Or.inr (cyc7 0 1 2 3 6 4 5 (by decide) w0.2 b1_2 w2.2 b3_6 (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b0_5))
                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                    · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                        · exact Or.inl (cyc7 0 1 6 7 8 3 2 (by decide) w0.1 r1_6 w6.1 r7_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                        · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                          · exact Or.inl (cyc7 0 4 5 2 3 8 7 (by decide) r0_4 w4.1 (G.rsymm _ _ r2_5) w2.1 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r0_7))
                          · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                · exact Or.inl (cyc7 0 1 3 8 7 5 4 (by decide) w0.1 r1_3 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                    · exact Or.inl (cyc7 0 1 3 2 6 7 8 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                      · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                          · exact Or.inl (cyc7 0 1 8 7 3 2 4 (by decide) w0.1 r1_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) r2_4 (G.rsymm _ _ r0_4))
                                          · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                                            · exact Or.inl (cyc7 0 2 1 8 7 3 4 (by decide) r0_2 (G.rsymm _ _ r1_2) r1_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r3_7) r3_4 (G.rsymm _ _ r0_4))
                                            · exact Or.inr (cyc7 1 2 4 8 5 7 6 (by decide) b1_2 b2_4 b4_8 (G.bsymm _ _ b5_8) b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b1_6))
                                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                                          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                            · exact Or.inl (cyc7 0 1 3 4 2 7 8 (by decide) w0.1 r1_3 r3_4 (G.rsymm _ _ r2_4) r2_7 r7_8 (G.rsymm _ _ r0_8))
                                            · exact Or.inr (cyc7 1 5 7 6 2 4 8 (by decide) b1_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) b2_4 b4_8 (G.bsymm _ _ b1_8))
                                          · exact Or.inr (cyc7 1 5 2 7 6 4 8 (by decide) b1_5 (G.bsymm _ _ b2_5) b2_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b1_8))
                                      · exact Or.inr (cyc7 1 5 8 4 3 2 6 (by decide) b1_5 b5_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b1_6))
                                  · exact Or.inr (cyc7 0 1 5 7 6 4 8 (by decide) w0.2 b1_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b0_8))
                              · exact Or.inr (cyc7 1 3 2 5 8 4 6 (by decide) b1_3 (G.bsymm _ _ w2.2) b2_5 b5_8 (G.bsymm _ _ b4_8) b4_6 (G.bsymm _ _ b1_6))
                            · exact Or.inr (cyc7 0 1 6 4 5 2 3 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b2_5) w2.2 (G.bsymm _ _ b0_3))
                      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                            · exact Or.inl (cyc7 0 1 2 7 3 5 4 (by decide) w0.1 r1_2 r2_7 (G.rsymm _ _ r3_7) r3_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                              · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                                · exact Or.inl (cyc7 0 4 1 2 3 7 6 (by decide) r0_4 (G.rsymm _ _ r1_4) r1_2 w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                    · exact Or.inl (cyc7 0 1 2 3 7 5 4 (by decide) w0.1 r1_2 w2.1 r3_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                    · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                        · exact Or.inl (cyc7 0 1 3 2 6 7 8 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                                        · exact Or.inr (cyc7 1 3 8 4 6 7 5 (by decide) b1_3 b3_8 (G.bsymm _ _ b4_8) b4_6 w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ b1_5))
                                      · exact Or.inr (cyc7 0 1 4 6 5 3 8 (by decide) w0.2 b1_4 b4_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ b3_5) b3_8 (G.bsymm _ _ b0_8))
                                  · exact Or.inr (cyc7 1 4 6 2 3 8 5 (by decide) b1_4 b4_6 (G.bsymm _ _ b2_6) w2.2 b3_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b1_5))
                              · exact Or.inr (cyc7 0 1 5 3 8 4 6 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) b3_8 (G.bsymm _ _ b4_8) b4_6 (G.bsymm _ _ b0_6))
                          · exact Or.inr (cyc7 1 2 3 8 4 6 5 (by decide) b1_2 w2.2 b3_8 (G.bsymm _ _ b4_8) b4_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ b1_5))
                        · exact Or.inr (cyc7 2 3 8 4 5 6 7 (by decide) w2.2 b3_8 (G.bsymm _ _ b4_8) w4.2 b5_6 w6.2 (G.bsymm _ _ b2_7))
                    · exact Or.inr (cyc7 0 1 5 8 4 6 7 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b4_8) b4_6 w6.2 (G.bsymm _ _ b0_7))
              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                    · exact Or.inl (cyc7 0 4 5 7 3 2 8 (by decide) r0_4 w4.1 r5_7 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r0_8))
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                      · exact Or.inl (cyc7 0 1 6 7 3 2 8 (by decide) w0.1 r1_6 w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r0_8))
                      · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                            · exact Or.inl (cyc7 0 2 8 3 6 7 4 (by decide) r0_2 r2_8 (G.rsymm _ _ r3_8) r3_6 w6.1 (G.rsymm _ _ r4_7) (G.rsymm _ _ r0_4))
                            · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                              · exact Or.inl (cyc7 0 1 8 2 3 7 4 (by decide) w0.1 r1_8 (G.rsymm _ _ r2_8) w2.1 r3_7 (G.rsymm _ _ r4_7) (G.rsymm _ _ r0_4))
                              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                · exact Or.inl (cyc7 0 2 5 4 7 3 8 (by decide) r0_2 r2_5 (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r0_8))
                                · exact Or.inr (cyc7 1 5 2 3 6 7 8 (by decide) b1_5 (G.bsymm _ _ b2_5) w2.2 b3_6 w6.2 b7_8 (G.bsymm _ _ b1_8))
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                              · exact Or.inl (cyc7 0 1 3 8 2 5 4 (by decide) w0.1 r1_3 r3_8 (G.rsymm _ _ r2_8) r2_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                                · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                  · exact Or.inl (cyc7 0 1 3 7 6 8 2 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                                  · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                                    · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                      · exact Or.inl (cyc7 0 1 2 3 8 5 4 (by decide) w0.1 r1_2 w2.1 r3_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                          · exact Or.inl (cyc7 0 1 2 8 3 7 6 (by decide) w0.1 r1_2 r2_8 (G.rsymm _ _ r3_8) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                          · exact Or.inr (cyc7 0 1 5 4 7 8 6 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_7 b7_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
                                        · exact Or.inr (cyc7 1 5 2 3 4 7 6 (by decide) b1_5 (G.bsymm _ _ b2_5) w2.2 b3_4 b4_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b1_6))
                                    · exact Or.inr (cyc7 1 2 5 4 7 8 6 (by decide) b1_2 b2_5 (G.bsymm _ _ w4.2) b4_7 b7_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b1_6))
                                · exact Or.inr (cyc7 0 1 6 4 5 2 3 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b2_5) w2.2 (G.bsymm _ _ b0_3))
                            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                              · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                  · exact Or.inl (cyc7 0 4 2 6 7 3 8 (by decide) r0_4 (G.rsymm _ _ r2_4) r2_6 w6.1 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r0_8))
                                  · exact Or.inr (cyc7 1 3 2 6 4 7 5 (by decide) b1_3 (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b4_6) b4_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ b1_5))
                                · exact Or.inr (cyc7 1 3 2 7 4 5 6 (by decide) b1_3 (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ b4_7) w4.2 b5_6 (G.bsymm _ _ b1_6))
                              · exact Or.inr (cyc7 1 3 2 4 5 7 6 (by decide) b1_3 (G.bsymm _ _ w2.2) b2_4 w4.2 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b1_6))
                        · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                              · exact Or.inl (cyc7 0 1 3 7 6 2 8 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) r2_8 (G.rsymm _ _ r0_8))
                              · exact Or.inr (cyc7 1 5 7 8 3 2 6 (by decide) b1_5 b5_7 b7_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b1_6))
                            · exact Or.inr (cyc7 1 3 8 7 5 4 6 (by decide) b1_3 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b1_6))
                          · exact Or.inr (cyc7 0 1 5 6 7 8 3 (by decide) w0.2 b1_5 b5_6 w6.2 b7_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ b0_3))
                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                        · exact Or.inl (cyc7 0 1 2 3 7 5 4 (by decide) w0.1 r1_2 w2.1 r3_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                        · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                          · exact Or.inl (cyc7 0 1 2 3 7 6 8 (by decide) w0.1 r1_2 w2.1 r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r0_8))
                          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                            · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                · exact Or.inl (cyc7 0 1 2 6 7 3 4 (by decide) w0.1 r1_2 r2_6 w6.1 (G.rsymm _ _ r3_7) r3_4 (G.rsymm _ _ r0_4))
                                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                  · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                    · exact Or.inl (cyc7 0 1 2 3 4 5 8 (by decide) w0.1 r1_2 w2.1 r3_4 w4.1 r5_8 (G.rsymm _ _ r0_8))
                                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                      · exact Or.inl (cyc7 0 4 7 3 2 1 8 (by decide) r0_4 r4_7 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) (G.rsymm _ _ r1_2) r1_8 (G.rsymm _ _ r0_8))
                                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                        · exact Or.inl (cyc7 0 4 5 3 2 1 8 (by decide) r0_4 w4.1 (G.rsymm _ _ r3_5) (G.rsymm _ _ w2.1) (G.rsymm _ _ r1_2) r1_8 (G.rsymm _ _ r0_8))
                                        · exact Or.inr (cyc7 2 3 5 4 6 7 8 (by decide) w2.2 b3_5 (G.bsymm _ _ w4.2) b4_6 w6.2 b7_8 (G.bsymm _ _ b2_8))
                                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                    · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                        · exact Or.inl (cyc7 0 1 6 7 3 2 4 (by decide) w0.1 r1_6 w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) r2_4 (G.rsymm _ _ r0_4))
                                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                          · exact Or.inl (cyc7 0 1 2 4 5 3 7 (by decide) w0.1 r1_2 r2_4 w4.1 (G.rsymm _ _ r3_5) r3_7 (G.rsymm _ _ r0_7))
                                          · exact Or.inr (cyc7 1 5 3 2 6 7 8 (by decide) b1_5 (G.bsymm _ _ b3_5) (G.bsymm _ _ w2.2) b2_6 w6.2 b7_8 (G.bsymm _ _ b1_8))
                                      · exact Or.inr (cyc7 1 5 4 2 6 7 8 (by decide) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4) b2_6 w6.2 b7_8 (G.bsymm _ _ b1_8))
                                    · exact Or.inr (cyc7 0 1 5 4 6 8 7 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_6 b6_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b0_7))
                              · exact Or.inr (cyc7 0 1 5 6 8 2 3 (by decide) w0.2 b1_5 b5_6 b6_8 (G.bsymm _ _ b2_8) w2.2 (G.bsymm _ _ b0_3))
                            · exact Or.inr (cyc7 2 3 4 5 6 7 8 (by decide) w2.2 b3_4 w4.2 b5_6 w6.2 b7_8 (G.bsymm _ _ b2_8))
                      · exact Or.inr (cyc7 1 2 8 7 6 4 5 (by decide) b1_2 b2_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b1_5))
                    · exact Or.inr (cyc7 1 3 2 8 7 6 5 (by decide) b1_3 (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b5_6) (G.bsymm _ _ b1_5))
                · exact Or.inr (cyc7 0 1 5 4 6 7 8 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
          · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
            · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
              · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                · exact Or.inl (cyc7 0 1 4 5 3 7 2 (by decide) w0.1 r1_4 w4.1 (G.rsymm _ _ r3_5) r3_7 (G.rsymm _ _ r2_7) (G.rsymm _ _ r0_2))
                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                  · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                    · exact Or.inl (cyc7 0 2 7 3 5 4 8 (by decide) r0_2 r2_7 (G.rsymm _ _ r3_7) r3_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r0_8))
                    · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                        · exact Or.inl (cyc7 0 2 3 7 6 5 8 (by decide) r0_2 w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r5_6) r5_8 (G.rsymm _ _ r0_8))
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                          · exact Or.inl (cyc7 0 2 6 7 3 5 8 (by decide) r0_2 r2_6 w6.1 (G.rsymm _ _ r3_7) r3_5 r5_8 (G.rsymm _ _ r0_8))
                          · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                            · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                              · exact Or.inl (cyc7 0 2 3 7 4 5 8 (by decide) r0_2 w2.1 r3_7 (G.rsymm _ _ r4_7) w4.1 r5_8 (G.rsymm _ _ r0_8))
                              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                  · exact Or.inl (cyc7 0 1 3 7 2 5 8 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ r2_7) r2_5 r5_8 (G.rsymm _ _ r0_8))
                                  · exact Or.inr (cyc7 0 1 5 2 6 7 4 (by decide) w0.2 b1_5 (G.bsymm _ _ b2_5) b2_6 w6.2 (G.bsymm _ _ b4_7) (G.bsymm _ _ b0_4))
                                · exact Or.inr (cyc7 0 1 3 2 6 5 4 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                            · exact Or.inr (cyc7 0 1 4 5 6 2 3 (by decide) w0.2 b1_4 w4.2 b5_6 (G.bsymm _ _ b2_6) w2.2 (G.bsymm _ _ b0_3))
                      · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                          · exact Or.inl (cyc7 0 2 3 5 6 7 8 (by decide) r0_2 w2.1 r3_5 r5_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                          · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                              · exact Or.inl (cyc7 0 2 4 5 3 7 8 (by decide) r0_2 r2_4 w4.1 (G.rsymm _ _ r3_5) r3_7 r7_8 (G.rsymm _ _ r0_8))
                              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                    · exact Or.inl (cyc7 0 1 6 3 2 7 8 (by decide) w0.1 r1_6 (G.rsymm _ _ r3_6) (G.rsymm _ _ w2.1) r2_7 r7_8 (G.rsymm _ _ r0_8))
                                    · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                        · exact Or.inl (cyc7 0 2 5 3 6 7 8 (by decide) r0_2 r2_5 (G.rsymm _ _ r3_5) r3_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                          · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                            · exact Or.inl (cyc7 0 1 3 6 7 2 8 (by decide) w0.1 r1_3 r3_6 w6.1 (G.rsymm _ _ r2_7) r2_8 (G.rsymm _ _ r0_8))
                                            · exact Or.inr (cyc7 0 1 6 5 2 8 4 (by decide) w0.2 b1_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ b2_5) b2_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b0_4))
                                          · exact Or.inr (cyc7 0 1 3 2 5 6 4 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_5 b5_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                                      · exact Or.inr (cyc7 0 1 5 8 3 2 4 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) b2_4 (G.bsymm _ _ b0_4))
                                  · exact Or.inr (cyc7 0 1 5 6 3 2 4 (by decide) w0.2 b1_5 b5_6 (G.bsymm _ _ b3_6) (G.bsymm _ _ w2.2) b2_4 (G.bsymm _ _ b0_4))
                                · exact Or.inr (cyc7 0 1 5 6 4 2 3 (by decide) w0.2 b1_5 b5_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b2_4) w2.2 (G.bsymm _ _ b0_3))
                            · exact Or.inr (cyc7 0 1 4 8 5 6 7 (by decide) w0.2 b1_4 b4_8 (G.bsymm _ _ b5_8) b5_6 w6.2 (G.bsymm _ _ b0_7))
                        · exact Or.inr (cyc7 0 1 5 8 7 6 4 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                  · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                    · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                      · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                        · exact Or.inl (cyc7 0 1 8 5 3 7 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r3_5) r3_7 (G.rsymm _ _ r2_7) (G.rsymm _ _ r0_2))
                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                          · exact Or.inl (cyc7 0 2 3 5 8 7 6 (by decide) r0_2 w2.1 r3_5 r5_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                              · exact Or.inl (cyc7 0 1 3 5 8 7 2 (by decide) w0.1 r1_3 r3_5 r5_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r2_7) (G.rsymm _ _ r0_2))
                              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                                    · exact Or.inl (cyc7 0 2 6 7 8 5 3 (by decide) r0_2 r2_6 w6.1 r7_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r3_5) (G.rsymm _ _ r0_3))
                                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                        · exact Or.inl (cyc7 0 1 6 7 3 5 2 (by decide) w0.1 r1_6 w6.1 (G.rsymm _ _ r3_7) r3_5 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                            · exact Or.inl (cyc7 2 4 5 3 8 7 6 (by decide) r2_4 w4.1 (G.rsymm _ _ r3_5) r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6))
                                            · exact Or.inr (cyc7 0 3 8 1 5 4 6 (by decide) b0_3 b3_8 (G.bsymm _ _ b1_8) b1_5 (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b0_6))
                                          · exact Or.inr (cyc7 0 3 2 4 5 1 6 (by decide) b0_3 (G.bsymm _ _ w2.2) b2_4 w4.2 (G.bsymm _ _ b1_5) b1_6 (G.bsymm _ _ b0_6))
                                      · exact Or.inr (cyc7 0 1 3 2 5 4 6 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_5 (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b0_6))
                                  · exact Or.inr (cyc7 0 4 5 1 3 2 8 (by decide) b0_4 w4.2 (G.bsymm _ _ b1_5) b1_3 (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b0_8))
                                · exact Or.inr (cyc7 0 4 5 1 3 2 6 (by decide) b0_4 w4.2 (G.bsymm _ _ b1_5) b1_3 (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b0_6))
                            · exact Or.inr (cyc7 0 4 6 7 5 1 8 (by decide) b0_4 b4_6 w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ b1_5) b1_8 (G.bsymm _ _ b0_8))
                      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                          · exact Or.inl (cyc7 0 1 7 3 5 4 2 (by decide) w0.1 r1_7 (G.rsymm _ _ r3_7) r3_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4) (G.rsymm _ _ r0_2))
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                            · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                              · exact Or.inl (cyc7 0 1 7 6 8 3 2 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                  · exact Or.inl (cyc7 0 1 3 8 7 6 2 (by decide) w0.1 r1_3 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) (G.rsymm _ _ r0_2))
                                  · exact Or.inr (cyc7 0 1 5 4 2 6 8 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4) b2_6 b6_8 (G.bsymm _ _ b0_8))
                                · exact Or.inr (cyc7 0 1 3 2 4 5 8 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_4 w4.2 b5_8 (G.bsymm _ _ b0_8))
                            · exact Or.inr (cyc7 0 1 5 4 2 3 8 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4) w2.2 b3_8 (G.bsymm _ _ b0_8))
                        · exact Or.inr (cyc7 0 1 7 6 4 5 8 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) w4.2 b5_8 (G.bsymm _ _ b0_8))
                    · exact Or.inr (cyc7 0 1 5 4 6 7 8 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                  · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                    · exact Or.inl (cyc7 0 1 8 3 7 6 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r3_8) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) (G.rsymm _ _ r0_2))
                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                      · exact Or.inl (cyc7 0 1 8 6 7 3 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                      · exact Or.inr (cyc7 0 1 5 3 8 6 4 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) b3_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                  · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                        · exact Or.inl (cyc7 0 1 3 7 6 8 2 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r2_8) (G.rsymm _ _ r0_2))
                        · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                            · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                              · exact Or.inl (cyc7 0 1 4 5 7 3 2 (by decide) w0.1 r1_4 w4.1 r5_7 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                              · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                · exact Or.inl (cyc7 2 3 4 5 7 6 8 (by decide) w2.1 r3_4 w4.1 r5_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r2_8))
                                · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                  · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                    · exact Or.inl (cyc7 0 2 6 8 4 5 7 (by decide) r0_2 r2_6 r6_8 (G.rsymm _ _ r4_8) w4.1 r5_7 (G.rsymm _ _ r0_7))
                                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                      · exact Or.inl (cyc7 0 1 6 8 2 3 7 (by decide) w0.1 r1_6 r6_8 (G.rsymm _ _ r2_8) w2.1 r3_7 (G.rsymm _ _ r0_7))
                                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                                          · exact Or.inl (cyc7 0 2 3 7 8 6 5 (by decide) r0_2 w2.1 r3_7 r7_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r5_6) (G.rsymm _ _ r0_5))
                                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                            · exact Or.inl (cyc7 0 2 3 8 6 7 5 (by decide) r0_2 w2.1 r3_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ r0_5))
                                            · exact Or.inr (cyc7 0 1 6 5 3 8 4 (by decide) w0.2 b1_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ b3_5) b3_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b0_4))
                                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                            · exact Or.inl (cyc7 0 2 4 5 7 8 6 (by decide) r0_2 r2_4 w4.1 r5_7 r7_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r0_6))
                                            · exact Or.inr (cyc7 0 1 6 4 2 3 5 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b2_4) w2.2 b3_5 (G.bsymm _ _ b0_5))
                                          · exact Or.inr (cyc7 0 5 3 1 8 4 6 (by decide) b0_5 (G.bsymm _ _ b3_5) (G.bsymm _ _ b1_3) b1_8 (G.bsymm _ _ b4_8) b4_6 (G.bsymm _ _ b0_6))
                                  · exact Or.inr (cyc7 0 1 3 5 4 6 7 (by decide) w0.2 b1_3 b3_5 (G.bsymm _ _ w4.2) b4_6 w6.2 (G.bsymm _ _ b0_7))
                            · exact Or.inr (cyc7 0 1 3 5 7 6 4 (by decide) w0.2 b1_3 b3_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                          · exact Or.inr (cyc7 1 3 5 4 6 7 8 (by decide) b1_3 b3_5 (G.bsymm _ _ w4.2) b4_6 w6.2 b7_8 (G.bsymm _ _ b1_8))
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                          · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                            · exact Or.inl (cyc7 0 1 4 5 7 2 3 (by decide) w0.1 r1_4 w4.1 r5_7 (G.rsymm _ _ r2_7) w2.1 (G.rsymm _ _ r0_3))
                            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                              · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                · exact Or.inl (cyc7 0 2 7 5 4 8 3 (by decide) r0_2 r2_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ r0_3))
                                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                  · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                    · exact Or.inl (cyc7 0 2 6 7 5 8 3 (by decide) r0_2 r2_6 w6.1 (G.rsymm _ _ r5_7) r5_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ r0_3))
                                    · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                        · exact Or.inl (cyc7 0 2 4 5 7 6 3 (by decide) r0_2 r2_4 w4.1 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r3_6) (G.rsymm _ _ r0_3))
                                        · exact Or.inr (cyc7 0 1 8 5 3 2 4 (by decide) w0.2 b1_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b3_5) (G.bsymm _ _ w2.2) b2_4 (G.bsymm _ _ b0_4))
                                      · exact Or.inr (cyc7 0 1 4 5 8 6 7 (by decide) w0.2 b1_4 w4.2 b5_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b0_7))
                                  · exact Or.inr (cyc7 0 1 5 3 6 8 4 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) b3_6 b6_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b0_4))
                              · exact Or.inr (cyc7 0 1 5 3 8 6 4 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) b3_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                          · exact Or.inr (cyc7 0 1 8 6 7 5 4 (by decide) w0.2 b1_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                        · exact Or.inr (cyc7 0 1 8 6 4 5 3 (by decide) w0.2 b1_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b3_5) (G.bsymm _ _ b0_3))
                    · exact Or.inr (cyc7 0 1 8 2 3 5 4 (by decide) w0.2 b1_8 (G.bsymm _ _ b2_8) w2.2 b3_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                · exact Or.inr (cyc7 0 1 5 3 2 6 4 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                  · exact Or.inl (cyc7 0 1 3 7 6 5 2 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r5_6) (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                      · exact Or.inl (cyc7 0 1 3 7 4 5 2 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ r4_7) w4.1 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                              · exact Or.inl (cyc7 0 1 2 6 7 5 3 (by decide) w0.1 r1_2 r2_6 w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ r3_5) (G.rsymm _ _ r0_3))
                              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                  · exact Or.inl (cyc7 0 1 8 6 2 5 3 (by decide) w0.1 r1_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r2_6) r2_5 (G.rsymm _ _ r3_5) (G.rsymm _ _ r0_3))
                                  · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                    · exact Or.inl (cyc7 0 1 8 7 3 5 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r3_7) r3_5 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                                    · exact Or.inr (cyc7 0 1 5 6 8 7 4 (by decide) w0.2 b1_5 b5_6 b6_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b4_7) (G.bsymm _ _ b0_4))
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                  · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                    · exact Or.inl (cyc7 0 1 2 8 6 7 3 (by decide) w0.1 r1_2 r2_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ r0_3))
                                    · exact Or.inr (cyc7 0 1 8 6 5 7 4 (by decide) w0.2 b1_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b5_6) b5_7 (G.bsymm _ _ b4_7) (G.bsymm _ _ b0_4))
                                  · exact Or.inr (cyc7 0 1 8 2 7 5 4 (by decide) w0.2 b1_8 (G.bsymm _ _ b2_8) b2_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                            · exact Or.inr (cyc7 0 1 5 6 2 7 4 (by decide) w0.2 b1_5 b5_6 (G.bsymm _ _ b2_6) b2_7 (G.bsymm _ _ b4_7) (G.bsymm _ _ b0_4))
                          · exact Or.inr (cyc7 0 1 5 3 2 7 4 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ b4_7) (G.bsymm _ _ b0_4))
                        · exact Or.inr (cyc7 0 1 2 7 6 5 4 (by decide) w0.2 b1_2 b2_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b5_6) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                    · exact Or.inr (cyc7 0 1 5 6 7 2 3 (by decide) w0.2 b1_5 b5_6 w6.2 (G.bsymm _ _ b2_7) w2.2 (G.bsymm _ _ b0_3))
                · exact Or.inr (cyc7 0 1 5 2 7 6 4 (by decide) w0.2 b1_5 (G.bsymm _ _ b2_5) b2_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
              · exact Or.inr (cyc7 0 1 3 2 7 6 4 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
        · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
          · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                  · exact Or.inl (cyc7 0 1 2 4 5 7 6 (by decide) w0.1 r1_2 r2_4 w4.1 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                      · exact Or.inl (cyc7 0 1 6 7 5 4 3 (by decide) w0.1 r1_6 w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) (G.rsymm _ _ r0_3))
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                        · exact Or.inl (cyc7 0 1 2 3 5 7 6 (by decide) w0.1 r1_2 w2.1 r3_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                          · exact Or.inl (cyc7 0 2 1 6 7 5 4 (by decide) r0_2 (G.rsymm _ _ r1_2) r1_6 w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                          · exact Or.inr (cyc7 0 1 5 3 7 6 4 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                    · exact Or.inr (cyc7 1 5 4 2 3 7 6 (by decide) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4) w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b1_6))
                · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                    · exact Or.inl (cyc7 0 3 2 1 4 7 6 (by decide) r0_3 (G.rsymm _ _ w2.1) (G.rsymm _ _ r1_2) r1_4 r4_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                      · exact Or.inl (cyc7 0 3 2 1 4 5 6 (by decide) r0_3 (G.rsymm _ _ w2.1) (G.rsymm _ _ r1_2) r1_4 w4.1 r5_6 (G.rsymm _ _ r0_6))
                      · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                        · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                          · exact Or.inl (cyc7 0 1 4 5 8 3 2 (by decide) w0.1 r1_4 w4.1 r5_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                          · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                              · exact Or.inl (cyc7 0 1 2 3 8 7 6 (by decide) w0.1 r1_2 w2.1 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                  · exact Or.inl (cyc7 0 1 4 5 3 2 8 (by decide) w0.1 r1_4 w4.1 (G.rsymm _ _ r3_5) (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r0_8))
                                  · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                      · exact Or.inl (cyc7 0 4 1 2 3 8 6 (by decide) r0_4 (G.rsymm _ _ r1_4) r1_2 w2.1 r3_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r0_6))
                                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                        · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                          · exact Or.inl (cyc7 0 3 2 4 1 7 6 (by decide) r0_3 (G.rsymm _ _ w2.1) r2_4 (G.rsymm _ _ r1_4) r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                              · exact Or.inl (cyc7 0 4 1 3 8 2 6 (by decide) r0_4 (G.rsymm _ _ r1_4) r1_3 r3_8 (G.rsymm _ _ r2_8) r2_6 (G.rsymm _ _ r0_6))
                                              · exact Or.inr (cyc7 1 3 5 4 6 8 7 (by decide) b1_3 b3_5 (G.bsymm _ _ w4.2) b4_6 b6_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b1_7))
                                            · exact Or.inr (cyc7 1 5 3 2 6 4 7 (by decide) b1_5 (G.bsymm _ _ b3_5) (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b4_6) b4_7 (G.bsymm _ _ b1_7))
                                        · exact Or.inr (cyc7 2 3 5 6 8 7 4 (by decide) w2.2 b3_5 b5_6 b6_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b4_7) (G.bsymm _ _ b2_4))
                                    · exact Or.inr (cyc7 0 1 5 3 7 6 4 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                                · exact Or.inr (cyc7 0 1 5 4 6 7 8 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                            · exact Or.inr (cyc7 2 3 7 4 6 5 8 (by decide) w2.2 b3_7 (G.bsymm _ _ b4_7) b4_6 (G.bsymm _ _ b5_6) b5_8 (G.bsymm _ _ b2_8))
                        · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                              · exact Or.inl (cyc7 0 3 2 1 4 5 8 (by decide) r0_3 (G.rsymm _ _ w2.1) (G.rsymm _ _ r1_2) r1_4 w4.1 r5_8 (G.rsymm _ _ r0_8))
                              · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                                  · exact Or.inl (cyc7 0 6 7 2 4 1 8 (by decide) r0_6 w6.1 (G.rsymm _ _ r2_7) r2_4 (G.rsymm _ _ r1_4) r1_8 (G.rsymm _ _ r0_8))
                                  · exact Or.inr (cyc7 2 3 8 5 4 6 7 (by decide) w2.2 b3_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) b4_6 w6.2 (G.bsymm _ _ b2_7))
                                · exact Or.inr (cyc7 2 3 8 5 6 7 4 (by decide) w2.2 b3_8 (G.bsymm _ _ b5_8) b5_6 w6.2 (G.bsymm _ _ b4_7) (G.bsymm _ _ b2_4))
                            · exact Or.inr (cyc7 0 1 5 4 7 3 8 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b0_8))
                          · exact Or.inr (cyc7 1 5 4 6 7 3 8 (by decide) b1_5 (G.bsymm _ _ w4.2) b4_6 w6.2 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b1_8))
                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                      · exact Or.inl (cyc7 0 1 2 5 4 7 6 (by decide) w0.1 r1_2 r2_5 (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                        · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · exact Or.inl (cyc7 0 1 2 3 8 7 6 (by decide) w0.1 r1_2 w2.1 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                            · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                              · exact Or.inl (cyc7 0 1 2 5 4 8 3 (by decide) w0.1 r1_2 r2_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ r0_3))
                              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                  · exact Or.inl (cyc7 0 1 2 5 4 3 8 (by decide) w0.1 r1_2 r2_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) r3_8 (G.rsymm _ _ r0_8))
                                  · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                      · exact Or.inl (cyc7 0 1 7 6 2 3 8 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) w2.1 r3_8 (G.rsymm _ _ r0_8))
                                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                          · exact Or.inl (cyc7 0 1 2 6 5 3 8 (by decide) w0.1 r1_2 r2_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ r3_5) r3_8 (G.rsymm _ _ r0_8))
                                          · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                            · exact Or.inl (cyc7 0 1 8 3 2 5 6 (by decide) w0.1 r1_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) r2_5 r5_6 (G.rsymm _ _ r0_6))
                                            · exact Or.inr (cyc7 1 5 3 4 6 7 8 (by decide) b1_5 (G.bsymm _ _ b3_5) b3_4 b4_6 w6.2 b7_8 (G.bsymm _ _ b1_8))
                                        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                            · exact Or.inl (cyc7 0 4 5 2 6 3 8 (by decide) r0_4 w4.1 (G.rsymm _ _ r2_5) r2_6 (G.rsymm _ _ r3_6) r3_8 (G.rsymm _ _ r0_8))
                                            · exact Or.inr (cyc7 0 1 5 6 7 3 4 (by decide) w0.2 b1_5 b5_6 w6.2 (G.bsymm _ _ b3_7) b3_4 (G.bsymm _ _ b0_4))
                                          · exact Or.inr (cyc7 1 4 8 7 3 6 5 (by decide) b1_4 b4_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b3_7) b3_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ b1_5))
                                    · exact Or.inr (cyc7 1 4 3 2 8 7 5 (by decide) b1_4 (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b5_7) (G.bsymm _ _ b1_5))
                                · exact Or.inr (cyc7 0 1 5 4 6 7 8 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                            · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                              · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                · exact Or.inl (cyc7 0 1 8 4 5 2 3 (by decide) w0.1 r1_8 (G.rsymm _ _ r4_8) w4.1 (G.rsymm _ _ r2_5) w2.1 (G.rsymm _ _ r0_3))
                                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                    · exact Or.inl (cyc7 0 3 2 5 8 1 6 (by decide) r0_3 (G.rsymm _ _ w2.1) r2_5 r5_8 (G.rsymm _ _ r1_8) r1_6 (G.rsymm _ _ r0_6))
                                    · exact Or.inr (cyc7 1 5 4 8 3 7 6 (by decide) b1_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b3_8) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b1_6))
                                  · exact Or.inr (cyc7 1 4 6 7 3 8 5 (by decide) b1_4 b4_6 w6.2 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b1_5))
                              · exact Or.inr (cyc7 1 5 4 6 7 3 8 (by decide) b1_5 (G.bsymm _ _ w4.2) b4_6 w6.2 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b1_8))
                            · exact Or.inr (cyc7 0 1 4 5 7 3 8 (by decide) w0.2 b1_4 w4.2 b5_7 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b0_8))
                        · exact Or.inr (cyc7 1 4 6 2 3 7 5 (by decide) b1_4 b4_6 (G.bsymm _ _ b2_6) w2.2 b3_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ b1_5))
                    · exact Or.inr (cyc7 1 4 6 7 3 2 5 (by decide) b1_4 b4_6 w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) b2_5 (G.bsymm _ _ b1_5))
              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                  · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                      · exact Or.inl (cyc7 0 1 7 6 5 2 3 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r5_6) (G.rsymm _ _ r2_5) w2.1 (G.rsymm _ _ r0_3))
                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                        · exact Or.inl (cyc7 0 1 7 5 4 3 2 (by decide) w0.1 r1_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) (G.rsymm _ _ r0_2))
                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                          · exact Or.inl (cyc7 0 1 7 4 5 2 3 (by decide) w0.1 r1_7 (G.rsymm _ _ r4_7) w4.1 (G.rsymm _ _ r2_5) w2.1 (G.rsymm _ _ r0_3))
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                              · exact Or.inl (cyc7 1 3 4 5 2 6 7 (by decide) r1_3 r3_4 w4.1 (G.rsymm _ _ r2_5) r2_6 w6.1 (G.rsymm _ _ r1_7))
                              · exact Or.inr (cyc7 0 1 5 7 3 2 6 (by decide) w0.2 b1_5 b5_7 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b0_6))
                            · exact Or.inr (cyc7 0 1 3 7 4 5 6 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ b4_7) w4.2 b5_6 (G.bsymm _ _ b0_6))
                    · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                        · exact Or.inl (cyc7 0 1 2 6 7 4 3 (by decide) w0.1 r1_2 r2_6 w6.1 (G.rsymm _ _ r4_7) (G.rsymm _ _ r3_4) (G.rsymm _ _ r0_3))
                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                            · exact Or.inl (cyc7 0 1 2 6 7 5 3 (by decide) w0.1 r1_2 r2_6 w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ r3_5) (G.rsymm _ _ r0_3))
                            · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                · exact Or.inl (cyc7 0 1 8 4 3 5 2 (by decide) w0.1 r1_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r3_4) r3_5 (G.rsymm _ _ r2_5) (G.rsymm _ _ r0_2))
                                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                  · exact Or.inl (cyc7 0 1 2 3 5 4 8 (by decide) w0.1 r1_2 w2.1 r3_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r0_8))
                                  · exact Or.inr (cyc7 0 6 4 5 7 1 8 (by decide) b0_6 (G.bsymm _ _ b4_6) w4.2 b5_7 (G.bsymm _ _ b1_7) b1_8 (G.bsymm _ _ b0_8))
                              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                  · exact Or.inl (cyc7 0 1 2 3 4 5 8 (by decide) w0.1 r1_2 w2.1 r3_4 w4.1 r5_8 (G.rsymm _ _ r0_8))
                                  · exact Or.inr (cyc7 0 1 5 8 4 7 6 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b4_8) b4_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                · exact Or.inr (cyc7 0 1 5 7 6 4 8 (by decide) w0.2 b1_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b0_8))
                          · exact Or.inr (cyc7 0 1 5 3 7 4 6 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) b3_7 (G.bsymm _ _ b4_7) b4_6 (G.bsymm _ _ b0_6))
                      · exact Or.inr (cyc7 1 5 4 6 2 3 7 (by decide) b1_5 (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b2_6) w2.2 b3_7 (G.bsymm _ _ b1_7))
                  · exact Or.inr (cyc7 0 1 5 4 3 7 6 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                · exact Or.inr (cyc7 0 1 5 2 3 7 6 (by decide) w0.2 b1_5 (G.bsymm _ _ b2_5) w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
            · exact Or.inr (cyc7 1 2 3 7 6 4 5 (by decide) b1_2 w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b1_5))
          · exact Or.inr (cyc7 0 1 5 4 6 7 3 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_6 w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ b0_3))
  · rcases G.cover 4 6 (by decide) (by decide) (by decide) with r4_6|b4_6
    · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r1_5|b1_5
      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r3_7|b3_7
        · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
          · exact Or.inl (cyc7 0 1 5 4 6 7 3 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_6 w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ r0_3))
          · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
            · exact Or.inl (cyc7 1 2 3 7 6 4 5 (by decide) r1_2 w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r1_5))
            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                · exact Or.inl (cyc7 0 1 5 2 3 7 6 (by decide) w0.1 r1_5 (G.rsymm _ _ r2_5) w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                  · exact Or.inl (cyc7 0 1 5 4 3 7 6 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                  · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                    · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                      · exact Or.inl (cyc7 1 5 4 6 2 3 7 (by decide) r1_5 (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r2_6) w2.1 r3_7 (G.rsymm _ _ r1_7))
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                          · exact Or.inl (cyc7 0 1 5 3 7 4 6 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) r3_7 (G.rsymm _ _ r4_7) r4_6 (G.rsymm _ _ r0_6))
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                            · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                · exact Or.inl (cyc7 0 1 5 7 6 4 8 (by decide) w0.1 r1_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r0_8))
                                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                  · exact Or.inl (cyc7 0 1 5 8 4 7 6 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r4_8) r4_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                  · exact Or.inr (cyc7 0 1 2 3 4 5 8 (by decide) w0.2 b1_2 w2.2 b3_4 w4.2 b5_8 (G.bsymm _ _ b0_8))
                              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                  · exact Or.inl (cyc7 0 6 4 5 7 1 8 (by decide) r0_6 (G.rsymm _ _ r4_6) w4.1 r5_7 (G.rsymm _ _ r1_7) r1_8 (G.rsymm _ _ r0_8))
                                  · exact Or.inr (cyc7 0 1 2 3 5 4 8 (by decide) w0.2 b1_2 w2.2 b3_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b0_8))
                                · exact Or.inr (cyc7 0 1 8 4 3 5 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b3_4) b3_5 (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
                            · exact Or.inr (cyc7 0 1 2 6 7 5 3 (by decide) w0.2 b1_2 b2_6 w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ b3_5) (G.bsymm _ _ b0_3))
                        · exact Or.inr (cyc7 0 1 2 6 7 4 3 (by decide) w0.2 b1_2 b2_6 w6.2 (G.bsymm _ _ b4_7) (G.bsymm _ _ b3_4) (G.bsymm _ _ b0_3))
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                            · exact Or.inl (cyc7 0 1 3 7 4 5 6 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ r4_7) w4.1 r5_6 (G.rsymm _ _ r0_6))
                            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                              · exact Or.inl (cyc7 0 1 5 7 3 2 6 (by decide) w0.1 r1_5 r5_7 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r0_6))
                              · exact Or.inr (cyc7 1 3 4 5 2 6 7 (by decide) b1_3 b3_4 w4.2 (G.bsymm _ _ b2_5) b2_6 w6.2 (G.bsymm _ _ b1_7))
                          · exact Or.inr (cyc7 0 1 7 4 5 2 3 (by decide) w0.2 b1_7 (G.bsymm _ _ b4_7) w4.2 (G.bsymm _ _ b2_5) w2.2 (G.bsymm _ _ b0_3))
                        · exact Or.inr (cyc7 0 1 7 5 4 3 2 (by decide) w0.2 b1_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                      · exact Or.inr (cyc7 0 1 7 6 5 2 3 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b5_6) (G.bsymm _ _ b2_5) w2.2 (G.bsymm _ _ b0_3))
              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                    · exact Or.inl (cyc7 1 4 6 7 3 2 5 (by decide) r1_4 r4_6 w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) r2_5 (G.rsymm _ _ r1_5))
                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                        · exact Or.inl (cyc7 1 4 6 2 3 7 5 (by decide) r1_4 r4_6 (G.rsymm _ _ r2_6) w2.1 r3_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ r1_5))
                        · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                            · exact Or.inl (cyc7 0 1 4 5 7 3 8 (by decide) w0.1 r1_4 w4.1 r5_7 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r0_8))
                            · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                              · exact Or.inl (cyc7 1 5 4 6 7 3 8 (by decide) r1_5 (G.rsymm _ _ w4.1) r4_6 w6.1 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r1_8))
                              · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                  · exact Or.inl (cyc7 1 4 6 7 3 8 5 (by decide) r1_4 r4_6 w6.1 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r1_5))
                                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                    · exact Or.inl (cyc7 1 5 4 8 3 7 6 (by decide) r1_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r3_8) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r1_6))
                                    · exact Or.inr (cyc7 0 3 2 5 8 1 6 (by decide) b0_3 (G.bsymm _ _ w2.2) b2_5 b5_8 (G.bsymm _ _ b1_8) b1_6 (G.bsymm _ _ b0_6))
                                · exact Or.inr (cyc7 0 1 8 4 5 2 3 (by decide) w0.2 b1_8 (G.bsymm _ _ b4_8) w4.2 (G.bsymm _ _ b2_5) w2.2 (G.bsymm _ _ b0_3))
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                · exact Or.inl (cyc7 0 1 5 4 6 7 8 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                  · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                    · exact Or.inl (cyc7 1 4 3 2 8 7 5 (by decide) r1_4 (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r5_7) (G.rsymm _ _ r1_5))
                                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                                        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                          · exact Or.inl (cyc7 1 4 8 7 3 6 5 (by decide) r1_4 r4_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r3_7) r3_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ r1_5))
                                          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                            · exact Or.inl (cyc7 0 1 5 6 7 3 4 (by decide) w0.1 r1_5 r5_6 w6.1 (G.rsymm _ _ r3_7) r3_4 (G.rsymm _ _ r0_4))
                                            · exact Or.inr (cyc7 0 4 5 2 6 3 8 (by decide) b0_4 w4.2 (G.bsymm _ _ b2_5) b2_6 (G.bsymm _ _ b3_6) b3_8 (G.bsymm _ _ b0_8))
                                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                          · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                            · exact Or.inl (cyc7 1 5 3 4 6 7 8 (by decide) r1_5 (G.rsymm _ _ r3_5) r3_4 r4_6 w6.1 r7_8 (G.rsymm _ _ r1_8))
                                            · exact Or.inr (cyc7 0 1 8 3 2 5 6 (by decide) w0.2 b1_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) b2_5 b5_6 (G.bsymm _ _ b0_6))
                                          · exact Or.inr (cyc7 0 1 2 6 5 3 8 (by decide) w0.2 b1_2 b2_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ b3_5) b3_8 (G.bsymm _ _ b0_8))
                                      · exact Or.inr (cyc7 0 1 7 6 2 3 8 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) w2.2 b3_8 (G.bsymm _ _ b0_8))
                                  · exact Or.inr (cyc7 0 1 2 5 4 3 8 (by decide) w0.2 b1_2 b2_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) b3_8 (G.bsymm _ _ b0_8))
                              · exact Or.inr (cyc7 0 1 2 5 4 8 3 (by decide) w0.2 b1_2 b2_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ b0_3))
                            · exact Or.inr (cyc7 0 1 2 3 8 7 6 (by decide) w0.2 b1_2 w2.2 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                      · exact Or.inr (cyc7 0 1 2 5 4 7 6 (by decide) w0.2 b1_2 b2_5 (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                      · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                        · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                          · exact Or.inl (cyc7 1 5 4 6 7 3 8 (by decide) r1_5 (G.rsymm _ _ w4.1) r4_6 w6.1 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r1_8))
                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                            · exact Or.inl (cyc7 0 1 5 4 7 3 8 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r0_8))
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                              · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                · exact Or.inl (cyc7 2 3 8 5 6 7 4 (by decide) w2.1 r3_8 (G.rsymm _ _ r5_8) r5_6 w6.1 (G.rsymm _ _ r4_7) (G.rsymm _ _ r2_4))
                                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                                  · exact Or.inl (cyc7 2 3 8 5 4 6 7 (by decide) w2.1 r3_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) r4_6 w6.1 (G.rsymm _ _ r2_7))
                                  · exact Or.inr (cyc7 0 6 7 2 4 1 8 (by decide) b0_6 w6.2 (G.bsymm _ _ b2_7) b2_4 (G.bsymm _ _ b1_4) b1_8 (G.bsymm _ _ b0_8))
                              · exact Or.inr (cyc7 0 3 2 1 4 5 8 (by decide) b0_3 (G.bsymm _ _ w2.2) (G.bsymm _ _ b1_2) b1_4 w4.2 b5_8 (G.bsymm _ _ b0_8))
                        · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                          · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                            · exact Or.inl (cyc7 2 3 7 4 6 5 8 (by decide) w2.1 r3_7 (G.rsymm _ _ r4_7) r4_6 (G.rsymm _ _ r5_6) r5_8 (G.rsymm _ _ r2_8))
                            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                · exact Or.inl (cyc7 0 1 5 4 6 7 8 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                  · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                    · exact Or.inl (cyc7 0 1 5 3 7 6 4 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                        · exact Or.inl (cyc7 2 3 5 6 8 7 4 (by decide) w2.1 r3_5 r5_6 r6_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r4_7) (G.rsymm _ _ r2_4))
                                        · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                            · exact Or.inl (cyc7 1 5 3 2 6 4 7 (by decide) r1_5 (G.rsymm _ _ r3_5) (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r4_6) r4_7 (G.rsymm _ _ r1_7))
                                            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                              · exact Or.inl (cyc7 1 3 5 4 6 8 7 (by decide) r1_3 r3_5 (G.rsymm _ _ w4.1) r4_6 r6_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r1_7))
                                              · exact Or.inr (cyc7 0 4 1 3 8 2 6 (by decide) b0_4 (G.bsymm _ _ b1_4) b1_3 b3_8 (G.bsymm _ _ b2_8) b2_6 (G.bsymm _ _ b0_6))
                                          · exact Or.inr (cyc7 0 3 2 4 1 7 6 (by decide) b0_3 (G.bsymm _ _ w2.2) b2_4 (G.bsymm _ _ b1_4) b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                      · exact Or.inr (cyc7 0 4 1 2 3 8 6 (by decide) b0_4 (G.bsymm _ _ b1_4) b1_2 w2.2 b3_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
                                  · exact Or.inr (cyc7 0 1 4 5 3 2 8 (by decide) w0.2 b1_4 w4.2 (G.bsymm _ _ b3_5) (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b0_8))
                              · exact Or.inr (cyc7 0 1 2 3 8 7 6 (by decide) w0.2 b1_2 w2.2 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                          · exact Or.inr (cyc7 0 1 4 5 8 3 2 (by decide) w0.2 b1_4 w4.2 b5_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                      · exact Or.inr (cyc7 0 3 2 1 4 5 6 (by decide) b0_3 (G.bsymm _ _ w2.2) (G.bsymm _ _ b1_2) b1_4 w4.2 b5_6 (G.bsymm _ _ b0_6))
                    · exact Or.inr (cyc7 0 3 2 1 4 7 6 (by decide) b0_3 (G.bsymm _ _ w2.2) (G.bsymm _ _ b1_2) b1_4 b4_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                    · exact Or.inl (cyc7 1 5 4 2 3 7 6 (by decide) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4) w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r1_6))
                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                          · exact Or.inl (cyc7 0 1 5 3 7 6 4 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                          · exact Or.inr (cyc7 0 2 1 6 7 5 4 (by decide) b0_2 (G.bsymm _ _ b1_2) b1_6 w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                        · exact Or.inr (cyc7 0 1 2 3 5 7 6 (by decide) w0.2 b1_2 w2.2 b3_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                      · exact Or.inr (cyc7 0 1 6 7 5 4 3 (by decide) w0.2 b1_6 w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) (G.bsymm _ _ b0_3))
                  · exact Or.inr (cyc7 0 1 2 4 5 7 6 (by decide) w0.2 b1_2 b2_4 w4.2 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
          · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
              · exact Or.inl (cyc7 0 1 3 2 7 6 4 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                · exact Or.inl (cyc7 0 1 5 2 7 6 4 (by decide) w0.1 r1_5 (G.rsymm _ _ r2_5) r2_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                    · exact Or.inl (cyc7 0 1 5 6 7 2 3 (by decide) w0.1 r1_5 r5_6 w6.1 (G.rsymm _ _ r2_7) w2.1 (G.rsymm _ _ r0_3))
                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                        · exact Or.inl (cyc7 0 1 2 7 6 5 4 (by decide) w0.1 r1_2 r2_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r5_6) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                          · exact Or.inl (cyc7 0 1 5 3 2 7 4 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ r4_7) (G.rsymm _ _ r0_4))
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                            · exact Or.inl (cyc7 0 1 5 6 2 7 4 (by decide) w0.1 r1_5 r5_6 (G.rsymm _ _ r2_6) r2_7 (G.rsymm _ _ r4_7) (G.rsymm _ _ r0_4))
                            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                  · exact Or.inl (cyc7 0 1 8 2 7 5 4 (by decide) w0.1 r1_8 (G.rsymm _ _ r2_8) r2_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                  · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                    · exact Or.inl (cyc7 0 1 8 6 5 7 4 (by decide) w0.1 r1_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r5_6) r5_7 (G.rsymm _ _ r4_7) (G.rsymm _ _ r0_4))
                                    · exact Or.inr (cyc7 0 1 2 8 6 7 3 (by decide) w0.2 b1_2 b2_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ b0_3))
                                · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                  · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                    · exact Or.inl (cyc7 0 1 5 6 8 7 4 (by decide) w0.1 r1_5 r5_6 r6_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r4_7) (G.rsymm _ _ r0_4))
                                    · exact Or.inr (cyc7 0 1 8 7 3 5 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b3_7) b3_5 (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
                                  · exact Or.inr (cyc7 0 1 8 6 2 5 3 (by decide) w0.2 b1_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b2_6) b2_5 (G.bsymm _ _ b3_5) (G.bsymm _ _ b0_3))
                              · exact Or.inr (cyc7 0 1 2 6 7 5 3 (by decide) w0.2 b1_2 b2_6 w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ b3_5) (G.bsymm _ _ b0_3))
                      · exact Or.inr (cyc7 0 1 3 7 4 5 2 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ b4_7) w4.2 (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
                  · exact Or.inr (cyc7 0 1 3 7 6 5 2 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b5_6) (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
            · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                · exact Or.inl (cyc7 0 1 5 3 2 6 4 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                  · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                    · exact Or.inl (cyc7 0 1 8 2 3 5 4 (by decide) w0.1 r1_8 (G.rsymm _ _ r2_8) w2.1 r3_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                        · exact Or.inl (cyc7 0 1 8 6 4 5 3 (by decide) w0.1 r1_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r3_5) (G.rsymm _ _ r0_3))
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                          · exact Or.inl (cyc7 0 1 8 6 7 5 4 (by decide) w0.1 r1_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                          · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                              · exact Or.inl (cyc7 0 1 5 3 8 6 4 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) r3_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                              · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                  · exact Or.inl (cyc7 0 1 5 3 6 8 4 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) r3_6 r6_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r0_4))
                                  · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                    · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                      · exact Or.inl (cyc7 0 1 4 5 8 6 7 (by decide) w0.1 r1_4 w4.1 r5_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r0_7))
                                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                        · exact Or.inl (cyc7 0 1 8 5 3 2 4 (by decide) w0.1 r1_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r3_5) (G.rsymm _ _ w2.1) r2_4 (G.rsymm _ _ r0_4))
                                        · exact Or.inr (cyc7 0 2 4 5 7 6 3 (by decide) b0_2 b2_4 w4.2 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b3_6) (G.bsymm _ _ b0_3))
                                    · exact Or.inr (cyc7 0 2 6 7 5 8 3 (by decide) b0_2 b2_6 w6.2 (G.bsymm _ _ b5_7) b5_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ b0_3))
                                · exact Or.inr (cyc7 0 2 7 5 4 8 3 (by decide) b0_2 b2_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ b0_3))
                            · exact Or.inr (cyc7 0 1 4 5 7 2 3 (by decide) w0.2 b1_4 w4.2 b5_7 (G.bsymm _ _ b2_7) w2.2 (G.bsymm _ _ b0_3))
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                        · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                          · exact Or.inl (cyc7 1 3 5 4 6 7 8 (by decide) r1_3 r3_5 (G.rsymm _ _ w4.1) r4_6 w6.1 r7_8 (G.rsymm _ _ r1_8))
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                            · exact Or.inl (cyc7 0 1 3 5 7 6 4 (by decide) w0.1 r1_3 r3_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                            · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                              · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                  · exact Or.inl (cyc7 0 1 3 5 4 6 7 (by decide) w0.1 r1_3 r3_5 (G.rsymm _ _ w4.1) r4_6 w6.1 (G.rsymm _ _ r0_7))
                                  · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                          · exact Or.inl (cyc7 0 5 3 1 8 4 6 (by decide) r0_5 (G.rsymm _ _ r3_5) (G.rsymm _ _ r1_3) r1_8 (G.rsymm _ _ r4_8) r4_6 (G.rsymm _ _ r0_6))
                                          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                            · exact Or.inl (cyc7 0 1 6 4 2 3 5 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r2_4) w2.1 r3_5 (G.rsymm _ _ r0_5))
                                            · exact Or.inr (cyc7 0 2 4 5 7 8 6 (by decide) b0_2 b2_4 w4.2 b5_7 b7_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
                                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                            · exact Or.inl (cyc7 0 1 6 5 3 8 4 (by decide) w0.1 r1_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ r3_5) r3_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r0_4))
                                            · exact Or.inr (cyc7 0 2 3 8 6 7 5 (by decide) b0_2 w2.2 b3_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ b0_5))
                                          · exact Or.inr (cyc7 0 2 3 7 8 6 5 (by decide) b0_2 w2.2 b3_7 b7_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b5_6) (G.bsymm _ _ b0_5))
                                      · exact Or.inr (cyc7 0 1 6 8 2 3 7 (by decide) w0.2 b1_6 b6_8 (G.bsymm _ _ b2_8) w2.2 b3_7 (G.bsymm _ _ b0_7))
                                    · exact Or.inr (cyc7 0 2 6 8 4 5 7 (by decide) b0_2 b2_6 b6_8 (G.bsymm _ _ b4_8) w4.2 b5_7 (G.bsymm _ _ b0_7))
                                · exact Or.inr (cyc7 2 3 4 5 7 6 8 (by decide) w2.2 b3_4 w4.2 b5_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b2_8))
                              · exact Or.inr (cyc7 0 1 4 5 7 3 2 (by decide) w0.2 b1_4 w4.2 b5_7 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                        · exact Or.inr (cyc7 0 1 3 7 6 8 2 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                  · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                    · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                      · exact Or.inl (cyc7 0 1 5 3 8 6 4 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) r3_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                      · exact Or.inr (cyc7 0 1 8 6 7 3 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                    · exact Or.inr (cyc7 0 1 8 3 7 6 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b3_8) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) (G.bsymm _ _ b0_2))
              · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                  · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                    · exact Or.inl (cyc7 0 1 5 4 6 7 8 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                    · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                        · exact Or.inl (cyc7 0 1 7 6 4 5 8 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) w4.1 r5_8 (G.rsymm _ _ r0_8))
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                            · exact Or.inl (cyc7 0 1 5 4 2 3 8 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4) w2.1 r3_8 (G.rsymm _ _ r0_8))
                            · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                · exact Or.inl (cyc7 0 1 3 2 4 5 8 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_4 w4.1 r5_8 (G.rsymm _ _ r0_8))
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                  · exact Or.inl (cyc7 0 1 5 4 2 6 8 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4) r2_6 r6_8 (G.rsymm _ _ r0_8))
                                  · exact Or.inr (cyc7 0 1 3 8 7 6 2 (by decide) w0.2 b1_3 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) (G.bsymm _ _ b0_2))
                              · exact Or.inr (cyc7 0 1 7 6 8 3 2 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                          · exact Or.inr (cyc7 0 1 7 3 5 4 2 (by decide) w0.2 b1_7 (G.bsymm _ _ b3_7) b3_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4) (G.bsymm _ _ b0_2))
                      · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                            · exact Or.inl (cyc7 0 4 6 7 5 1 8 (by decide) r0_4 r4_6 w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ r1_5) r1_8 (G.rsymm _ _ r0_8))
                            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                · exact Or.inl (cyc7 0 4 5 1 3 2 6 (by decide) r0_4 w4.1 (G.rsymm _ _ r1_5) r1_3 (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r0_6))
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                  · exact Or.inl (cyc7 0 4 5 1 3 2 8 (by decide) r0_4 w4.1 (G.rsymm _ _ r1_5) r1_3 (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r0_8))
                                  · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                      · exact Or.inl (cyc7 0 1 3 2 5 4 6 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_5 (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r0_6))
                                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                          · exact Or.inl (cyc7 0 3 2 4 5 1 6 (by decide) r0_3 (G.rsymm _ _ w2.1) r2_4 w4.1 (G.rsymm _ _ r1_5) r1_6 (G.rsymm _ _ r0_6))
                                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                            · exact Or.inl (cyc7 0 3 8 1 5 4 6 (by decide) r0_3 r3_8 (G.rsymm _ _ r1_8) r1_5 (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r0_6))
                                            · exact Or.inr (cyc7 2 4 5 3 8 7 6 (by decide) b2_4 w4.2 (G.bsymm _ _ b3_5) b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6))
                                        · exact Or.inr (cyc7 0 1 6 7 3 5 2 (by decide) w0.2 b1_6 w6.2 (G.bsymm _ _ b3_7) b3_5 (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
                                    · exact Or.inr (cyc7 0 2 6 7 8 5 3 (by decide) b0_2 b2_6 w6.2 b7_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b3_5) (G.bsymm _ _ b0_3))
                              · exact Or.inr (cyc7 0 1 3 5 8 7 2 (by decide) w0.2 b1_3 b3_5 b5_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b2_7) (G.bsymm _ _ b0_2))
                          · exact Or.inr (cyc7 0 2 3 5 8 7 6 (by decide) b0_2 w2.2 b3_5 b5_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                        · exact Or.inr (cyc7 0 1 8 5 3 7 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b3_5) b3_7 (G.bsymm _ _ b2_7) (G.bsymm _ _ b0_2))
                  · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                    · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                      · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                        · exact Or.inl (cyc7 0 1 5 8 7 6 4 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                          · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                            · exact Or.inl (cyc7 0 1 4 8 5 6 7 (by decide) w0.1 r1_4 r4_8 (G.rsymm _ _ r5_8) r5_6 w6.1 (G.rsymm _ _ r0_7))
                            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                                · exact Or.inl (cyc7 0 1 5 6 4 2 3 (by decide) w0.1 r1_5 r5_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r2_4) w2.1 (G.rsymm _ _ r0_3))
                                · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                  · exact Or.inl (cyc7 0 1 5 6 3 2 4 (by decide) w0.1 r1_5 r5_6 (G.rsymm _ _ r3_6) (G.rsymm _ _ w2.1) r2_4 (G.rsymm _ _ r0_4))
                                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                    · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                      · exact Or.inl (cyc7 0 1 5 8 3 2 4 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) r2_4 (G.rsymm _ _ r0_4))
                                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                          · exact Or.inl (cyc7 0 1 3 2 5 6 4 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_5 r5_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                                          · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                            · exact Or.inl (cyc7 0 1 6 5 2 8 4 (by decide) w0.1 r1_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ r2_5) r2_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r0_4))
                                            · exact Or.inr (cyc7 0 1 3 6 7 2 8 (by decide) w0.2 b1_3 b3_6 w6.2 (G.bsymm _ _ b2_7) b2_8 (G.bsymm _ _ b0_8))
                                        · exact Or.inr (cyc7 0 2 5 3 6 7 8 (by decide) b0_2 b2_5 (G.bsymm _ _ b3_5) b3_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                                    · exact Or.inr (cyc7 0 1 6 3 2 7 8 (by decide) w0.2 b1_6 (G.bsymm _ _ b3_6) (G.bsymm _ _ w2.2) b2_7 b7_8 (G.bsymm _ _ b0_8))
                              · exact Or.inr (cyc7 0 2 4 5 3 7 8 (by decide) b0_2 b2_4 w4.2 (G.bsymm _ _ b3_5) b3_7 b7_8 (G.bsymm _ _ b0_8))
                          · exact Or.inr (cyc7 0 2 3 5 6 7 8 (by decide) b0_2 w2.2 b3_5 b5_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                          · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                            · exact Or.inl (cyc7 0 1 4 5 6 2 3 (by decide) w0.1 r1_4 w4.1 r5_6 (G.rsymm _ _ r2_6) w2.1 (G.rsymm _ _ r0_3))
                            · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                · exact Or.inl (cyc7 0 1 3 2 6 5 4 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                  · exact Or.inl (cyc7 0 1 5 2 6 7 4 (by decide) w0.1 r1_5 (G.rsymm _ _ r2_5) r2_6 w6.1 (G.rsymm _ _ r4_7) (G.rsymm _ _ r0_4))
                                  · exact Or.inr (cyc7 0 1 3 7 2 5 8 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ b2_7) b2_5 b5_8 (G.bsymm _ _ b0_8))
                              · exact Or.inr (cyc7 0 2 3 7 4 5 8 (by decide) b0_2 w2.2 b3_7 (G.bsymm _ _ b4_7) w4.2 b5_8 (G.bsymm _ _ b0_8))
                          · exact Or.inr (cyc7 0 2 6 7 3 5 8 (by decide) b0_2 b2_6 w6.2 (G.bsymm _ _ b3_7) b3_5 b5_8 (G.bsymm _ _ b0_8))
                        · exact Or.inr (cyc7 0 2 3 7 6 5 8 (by decide) b0_2 w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b5_6) b5_8 (G.bsymm _ _ b0_8))
                    · exact Or.inr (cyc7 0 2 7 3 5 4 8 (by decide) b0_2 b2_7 (G.bsymm _ _ b3_7) b3_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b0_8))
                · exact Or.inr (cyc7 0 1 4 5 3 7 2 (by decide) w0.2 b1_4 w4.2 (G.bsymm _ _ b3_5) b3_7 (G.bsymm _ _ b2_7) (G.bsymm _ _ b0_2))
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                · exact Or.inl (cyc7 0 1 5 4 6 7 8 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                    · exact Or.inl (cyc7 1 3 2 8 7 6 5 (by decide) r1_3 (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r5_6) (G.rsymm _ _ r1_5))
                    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                      · exact Or.inl (cyc7 1 2 8 7 6 4 5 (by decide) r1_2 r2_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r1_5))
                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                        · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                            · exact Or.inl (cyc7 2 3 4 5 6 7 8 (by decide) w2.1 r3_4 w4.1 r5_6 w6.1 r7_8 (G.rsymm _ _ r2_8))
                            · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                              · exact Or.inl (cyc7 0 1 5 6 8 2 3 (by decide) w0.1 r1_5 r5_6 r6_8 (G.rsymm _ _ r2_8) w2.1 (G.rsymm _ _ r0_3))
                              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                    · exact Or.inl (cyc7 0 1 5 4 6 8 7 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_6 r6_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r0_7))
                                    · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                      · exact Or.inl (cyc7 1 5 4 2 6 7 8 (by decide) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4) r2_6 w6.1 r7_8 (G.rsymm _ _ r1_8))
                                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                          · exact Or.inl (cyc7 1 5 3 2 6 7 8 (by decide) r1_5 (G.rsymm _ _ r3_5) (G.rsymm _ _ w2.1) r2_6 w6.1 r7_8 (G.rsymm _ _ r1_8))
                                          · exact Or.inr (cyc7 0 1 2 4 5 3 7 (by decide) w0.2 b1_2 b2_4 w4.2 (G.bsymm _ _ b3_5) b3_7 (G.bsymm _ _ b0_7))
                                        · exact Or.inr (cyc7 0 1 6 7 3 2 4 (by decide) w0.2 b1_6 w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) b2_4 (G.bsymm _ _ b0_4))
                                  · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                        · exact Or.inl (cyc7 2 3 5 4 6 7 8 (by decide) w2.1 r3_5 (G.rsymm _ _ w4.1) r4_6 w6.1 r7_8 (G.rsymm _ _ r2_8))
                                        · exact Or.inr (cyc7 0 4 5 3 2 1 8 (by decide) b0_4 w4.2 (G.bsymm _ _ b3_5) (G.bsymm _ _ w2.2) (G.bsymm _ _ b1_2) b1_8 (G.bsymm _ _ b0_8))
                                      · exact Or.inr (cyc7 0 4 7 3 2 1 8 (by decide) b0_4 b4_7 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) (G.bsymm _ _ b1_2) b1_8 (G.bsymm _ _ b0_8))
                                    · exact Or.inr (cyc7 0 1 2 3 4 5 8 (by decide) w0.2 b1_2 w2.2 b3_4 w4.2 b5_8 (G.bsymm _ _ b0_8))
                                · exact Or.inr (cyc7 0 1 2 6 7 3 4 (by decide) w0.2 b1_2 b2_6 w6.2 (G.bsymm _ _ b3_7) b3_4 (G.bsymm _ _ b0_4))
                          · exact Or.inr (cyc7 0 1 2 3 7 6 8 (by decide) w0.2 b1_2 w2.2 b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b0_8))
                        · exact Or.inr (cyc7 0 1 2 3 7 5 4 (by decide) w0.2 b1_2 w2.2 b3_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                      · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                        · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                          · exact Or.inl (cyc7 0 1 5 6 7 8 3 (by decide) w0.1 r1_5 r5_6 w6.1 r7_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ r0_3))
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                            · exact Or.inl (cyc7 1 3 8 7 5 4 6 (by decide) r1_3 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r1_6))
                            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                              · exact Or.inl (cyc7 1 5 7 8 3 2 6 (by decide) r1_5 r5_7 r7_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r1_6))
                              · exact Or.inr (cyc7 0 1 3 7 6 2 8 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) b2_8 (G.bsymm _ _ b0_8))
                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                              · exact Or.inl (cyc7 1 3 2 4 5 7 6 (by decide) r1_3 (G.rsymm _ _ w2.1) r2_4 w4.1 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r1_6))
                              · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                                · exact Or.inl (cyc7 1 3 2 7 4 5 6 (by decide) r1_3 (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ r4_7) w4.1 r5_6 (G.rsymm _ _ r1_6))
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                  · exact Or.inl (cyc7 1 3 2 6 4 7 5 (by decide) r1_3 (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r4_6) r4_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ r1_5))
                                  · exact Or.inr (cyc7 0 4 2 6 7 3 8 (by decide) b0_4 (G.bsymm _ _ b2_4) b2_6 w6.2 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b0_8))
                            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                              · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                                · exact Or.inl (cyc7 0 1 6 4 5 2 3 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r2_5) w2.1 (G.rsymm _ _ r0_3))
                                · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                  · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                                    · exact Or.inl (cyc7 1 2 5 4 7 8 6 (by decide) r1_2 r2_5 (G.rsymm _ _ w4.1) r4_7 r7_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r1_6))
                                    · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                      · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                        · exact Or.inl (cyc7 1 5 2 3 4 7 6 (by decide) r1_5 (G.rsymm _ _ r2_5) w2.1 r3_4 r4_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r1_6))
                                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                          · exact Or.inl (cyc7 0 1 5 4 7 8 6 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_7 r7_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r0_6))
                                          · exact Or.inr (cyc7 0 1 2 8 3 7 6 (by decide) w0.2 b1_2 b2_8 (G.bsymm _ _ b3_8) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                      · exact Or.inr (cyc7 0 1 2 3 8 5 4 (by decide) w0.2 b1_2 w2.2 b3_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                                  · exact Or.inr (cyc7 0 1 3 7 6 8 2 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                              · exact Or.inr (cyc7 0 1 3 8 2 5 4 (by decide) w0.2 b1_3 b3_8 (G.bsymm _ _ b2_8) b2_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                            · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                · exact Or.inl (cyc7 1 5 2 3 6 7 8 (by decide) r1_5 (G.rsymm _ _ r2_5) w2.1 r3_6 w6.1 r7_8 (G.rsymm _ _ r1_8))
                                · exact Or.inr (cyc7 0 2 5 4 7 3 8 (by decide) b0_2 b2_5 (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b0_8))
                              · exact Or.inr (cyc7 0 1 8 2 3 7 4 (by decide) w0.2 b1_8 (G.bsymm _ _ b2_8) w2.2 b3_7 (G.bsymm _ _ b4_7) (G.bsymm _ _ b0_4))
                            · exact Or.inr (cyc7 0 2 8 3 6 7 4 (by decide) b0_2 b2_8 (G.bsymm _ _ b3_8) b3_6 w6.2 (G.bsymm _ _ b4_7) (G.bsymm _ _ b0_4))
                      · exact Or.inr (cyc7 0 1 6 7 3 2 8 (by decide) w0.2 b1_6 w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b0_8))
                    · exact Or.inr (cyc7 0 4 5 7 3 2 8 (by decide) b0_4 w4.2 b5_7 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b0_8))
              · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                    · exact Or.inl (cyc7 0 1 5 8 4 6 7 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r4_8) r4_6 w6.1 (G.rsymm _ _ r0_7))
                    · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                        · exact Or.inl (cyc7 2 3 8 4 5 6 7 (by decide) w2.1 r3_8 (G.rsymm _ _ r4_8) w4.1 r5_6 w6.1 (G.rsymm _ _ r2_7))
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                          · exact Or.inl (cyc7 1 2 3 8 4 6 5 (by decide) r1_2 w2.1 r3_8 (G.rsymm _ _ r4_8) r4_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ r1_5))
                          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                              · exact Or.inl (cyc7 0 1 5 3 8 4 6 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) r3_8 (G.rsymm _ _ r4_8) r4_6 (G.rsymm _ _ r0_6))
                              · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                  · exact Or.inl (cyc7 1 4 6 2 3 8 5 (by decide) r1_4 r4_6 (G.rsymm _ _ r2_6) w2.1 r3_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r1_5))
                                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                    · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                      · exact Or.inl (cyc7 0 1 4 6 5 3 8 (by decide) w0.1 r1_4 r4_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ r3_5) r3_8 (G.rsymm _ _ r0_8))
                                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                        · exact Or.inl (cyc7 1 3 8 4 6 7 5 (by decide) r1_3 r3_8 (G.rsymm _ _ r4_8) r4_6 w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ r1_5))
                                        · exact Or.inr (cyc7 0 1 3 2 6 7 8 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                                    · exact Or.inr (cyc7 0 1 2 3 7 5 4 (by decide) w0.2 b1_2 w2.2 b3_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                                · exact Or.inr (cyc7 0 4 1 2 3 7 6 (by decide) b0_4 (G.bsymm _ _ b1_4) b1_2 w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                            · exact Or.inr (cyc7 0 1 2 7 3 5 4 (by decide) w0.2 b1_2 b2_7 (G.bsymm _ _ b3_7) b3_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                        · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                          · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                            · exact Or.inl (cyc7 0 1 6 4 5 2 3 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r2_5) w2.1 (G.rsymm _ _ r0_3))
                            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                              · exact Or.inl (cyc7 1 3 2 5 8 4 6 (by decide) r1_3 (G.rsymm _ _ w2.1) r2_5 r5_8 (G.rsymm _ _ r4_8) r4_6 (G.rsymm _ _ r1_6))
                              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                  · exact Or.inl (cyc7 0 1 5 7 6 4 8 (by decide) w0.1 r1_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r0_8))
                                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                      · exact Or.inl (cyc7 1 5 8 4 3 2 6 (by decide) r1_5 r5_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r1_6))
                                      · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                                          · exact Or.inl (cyc7 1 5 2 7 6 4 8 (by decide) r1_5 (G.rsymm _ _ r2_5) r2_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r1_8))
                                          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                            · exact Or.inl (cyc7 1 5 7 6 2 4 8 (by decide) r1_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) r2_4 r4_8 (G.rsymm _ _ r1_8))
                                            · exact Or.inr (cyc7 0 1 3 4 2 7 8 (by decide) w0.2 b1_3 b3_4 (G.bsymm _ _ b2_4) b2_7 b7_8 (G.bsymm _ _ b0_8))
                                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                          · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                                            · exact Or.inl (cyc7 1 2 4 8 5 7 6 (by decide) r1_2 r2_4 r4_8 (G.rsymm _ _ r5_8) r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r1_6))
                                            · exact Or.inr (cyc7 0 2 1 8 7 3 4 (by decide) b0_2 (G.bsymm _ _ b1_2) b1_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b3_7) b3_4 (G.bsymm _ _ b0_4))
                                          · exact Or.inr (cyc7 0 1 8 7 3 2 4 (by decide) w0.2 b1_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) b2_4 (G.bsymm _ _ b0_4))
                                    · exact Or.inr (cyc7 0 1 3 2 6 7 8 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                                · exact Or.inr (cyc7 0 1 3 8 7 5 4 (by decide) w0.2 b1_3 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                          · exact Or.inr (cyc7 0 4 5 2 3 8 7 (by decide) b0_4 w4.2 (G.bsymm _ _ b2_5) w2.2 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b0_7))
                        · exact Or.inr (cyc7 0 1 6 7 8 3 2 (by decide) w0.2 b1_6 w6.2 b7_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                        · exact Or.inl (cyc7 0 1 2 3 6 4 5 (by decide) w0.1 r1_2 w2.1 r3_6 (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r0_5))
                        · exact Or.inr (cyc7 0 2 3 7 8 4 5 (by decide) b0_2 w2.2 b3_7 b7_8 (G.bsymm _ _ b4_8) w4.2 (G.bsymm _ _ b0_5))
                      · exact Or.inr (cyc7 0 1 2 3 7 8 4 (by decide) w0.2 b1_2 w2.2 b3_7 b7_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b0_4))
                    · exact Or.inr (cyc7 0 2 3 6 7 8 4 (by decide) b0_2 w2.2 b3_6 w6.2 b7_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b0_4))
                · exact Or.inr (cyc7 0 2 3 7 8 5 4 (by decide) b0_2 w2.2 b3_7 b7_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
            · exact Or.inr (cyc7 0 2 3 7 6 5 4 (by decide) b0_2 w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b5_6) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r3_7|b3_7
        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
          · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
            · exact Or.inl (cyc7 0 1 2 3 7 6 4 (by decide) w0.1 r1_2 w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                · exact Or.inl (cyc7 0 1 8 3 7 6 4 (by decide) w0.1 r1_8 (G.rsymm _ _ r3_8) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                  · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                    · exact Or.inl (cyc7 0 4 6 7 2 3 8 (by decide) r0_4 r4_6 w6.1 (G.rsymm _ _ r2_7) w2.1 r3_8 (G.rsymm _ _ r0_8))
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                      · exact Or.inl (cyc7 0 4 5 6 7 3 8 (by decide) r0_4 w4.1 r5_6 w6.1 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r0_8))
                      · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                        · exact Or.inl (cyc7 0 1 4 6 7 3 8 (by decide) w0.1 r1_4 r4_6 w6.1 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r0_8))
                        · exact Or.inr (cyc7 0 1 4 5 6 7 2 (by decide) w0.2 b1_4 w4.2 b5_6 w6.2 (G.bsymm _ _ b2_7) (G.bsymm _ _ b0_2))
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                    · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                        · exact Or.inl (cyc7 2 3 8 7 6 4 5 (by decide) w2.1 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r2_5))
                        · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                          · exact Or.inl (cyc7 0 1 6 7 8 3 4 (by decide) w0.1 r1_6 w6.1 r7_8 (G.rsymm _ _ r3_8) r3_4 (G.rsymm _ _ r0_4))
                          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                · exact Or.inl (cyc7 0 1 3 8 7 5 4 (by decide) w0.1 r1_3 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                    · exact Or.inl (cyc7 2 3 8 4 5 7 6 (by decide) w2.1 r3_8 (G.rsymm _ _ r4_8) w4.1 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6))
                                    · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                      · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                          · exact Or.inl (cyc7 0 4 3 8 5 7 6 (by decide) r0_4 (G.rsymm _ _ r3_4) r3_8 (G.rsymm _ _ r5_8) r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                                            · exact Or.inl (cyc7 0 4 3 8 5 6 7 (by decide) r0_4 (G.rsymm _ _ r3_4) r3_8 (G.rsymm _ _ r5_8) r5_6 w6.1 (G.rsymm _ _ r0_7))
                                            · exact Or.inr (cyc7 0 6 5 2 3 1 8 (by decide) b0_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ b2_5) w2.2 (G.bsymm _ _ b1_3) b1_8 (G.bsymm _ _ b0_8))
                                        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                          · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                            · exact Or.inl (cyc7 0 4 5 7 8 3 6 (by decide) r0_4 w4.1 r5_7 r7_8 (G.rsymm _ _ r3_8) r3_6 (G.rsymm _ _ r0_6))
                                            · exact Or.inr (cyc7 0 6 1 3 2 5 8 (by decide) b0_6 (G.bsymm _ _ b1_6) b1_3 (G.bsymm _ _ w2.2) b2_5 b5_8 (G.bsymm _ _ b0_8))
                                          · exact Or.inr (cyc7 0 1 3 6 2 5 8 (by decide) w0.2 b1_3 b3_6 (G.bsymm _ _ b2_6) b2_5 b5_8 (G.bsymm _ _ b0_8))
                                      · exact Or.inr (cyc7 0 7 6 2 3 1 8 (by decide) b0_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) w2.2 (G.bsymm _ _ b1_3) b1_8 (G.bsymm _ _ b0_8))
                                  · exact Or.inr (cyc7 0 1 3 2 5 4 8 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b0_8))
                              · exact Or.inr (cyc7 0 2 5 7 6 1 8 (by decide) b0_2 b2_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b1_6) b1_8 (G.bsymm _ _ b0_8))
                            · exact Or.inr (cyc7 0 1 6 7 4 5 2 (by decide) w0.2 b1_6 w6.2 (G.bsymm _ _ b4_7) w4.2 (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
                      · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                          · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                            · exact Or.inl (cyc7 0 1 7 3 6 5 4 (by decide) w0.1 r1_7 (G.rsymm _ _ r3_7) r3_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                                · exact Or.inl (cyc7 0 4 2 3 7 6 5 (by decide) r0_4 (G.rsymm _ _ r2_4) w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r5_6) (G.rsymm _ _ r0_5))
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                    · exact Or.inl (cyc7 0 1 3 2 6 5 4 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                    · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                        · exact Or.inl (cyc7 2 3 8 4 5 7 6 (by decide) w2.1 r3_8 (G.rsymm _ _ r4_8) w4.1 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6))
                                        · exact Or.inr (cyc7 0 2 3 1 5 7 8 (by decide) b0_2 w2.2 (G.bsymm _ _ b1_3) b1_5 b5_7 b7_8 (G.bsymm _ _ b0_8))
                                      · exact Or.inr (cyc7 0 2 1 7 8 4 5 (by decide) b0_2 (G.bsymm _ _ b1_2) b1_7 b7_8 (G.bsymm _ _ b4_8) w4.2 (G.bsymm _ _ b0_5))
                                  · exact Or.inr (cyc7 0 2 6 7 8 1 5 (by decide) b0_2 b2_6 w6.2 b7_8 (G.bsymm _ _ b1_8) b1_5 (G.bsymm _ _ b0_5))
                              · exact Or.inr (cyc7 0 2 4 5 1 7 8 (by decide) b0_2 b2_4 w4.2 (G.bsymm _ _ b1_5) b1_7 b7_8 (G.bsymm _ _ b0_8))
                          · exact Or.inr (cyc7 0 2 1 5 6 7 8 (by decide) b0_2 (G.bsymm _ _ b1_2) b1_5 b5_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                        · exact Or.inr (cyc7 0 1 2 3 6 7 8 (by decide) w0.2 b1_2 w2.2 b3_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                    · exact Or.inr (cyc7 0 2 3 4 5 1 8 (by decide) b0_2 w2.2 b3_4 w4.2 (G.bsymm _ _ b1_5) b1_8 (G.bsymm _ _ b0_8))
              · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                    · exact Or.inl (cyc7 0 1 3 7 6 8 4 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r0_4))
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                      · exact Or.inl (cyc7 2 3 7 6 8 4 5 (by decide) w2.1 r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r4_8) w4.1 (G.rsymm _ _ r2_5))
                      · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                        · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                          · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                            · exact Or.inl (cyc7 0 3 2 7 6 8 4 (by decide) r0_3 (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r0_4))
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                              · exact Or.inl (cyc7 0 3 7 6 8 5 4 (by decide) r0_3 r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                · exact Or.inl (cyc7 0 1 6 4 8 7 3 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r3_7) (G.rsymm _ _ r0_3))
                                · exact Or.inr (cyc7 1 3 8 5 2 7 6 (by decide) b1_3 b3_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b2_5) b2_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b1_6))
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                            · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                              · exact Or.inl (cyc7 0 1 6 8 7 5 4 (by decide) w0.1 r1_6 r6_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                  · exact Or.inl (cyc7 2 3 7 5 4 6 8 (by decide) w2.1 r3_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) r4_6 r6_8 (G.rsymm _ _ r2_8))
                                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                                    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                      · exact Or.inl (cyc7 0 1 8 6 5 7 4 (by decide) w0.1 r1_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r5_6) r5_7 (G.rsymm _ _ r4_7) (G.rsymm _ _ r0_4))
                                      · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                          · exact Or.inl (cyc7 2 3 7 5 6 8 4 (by decide) w2.1 r3_7 (G.rsymm _ _ r5_7) r5_6 r6_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r2_4))
                                          · exact Or.inr (cyc7 0 1 5 4 2 8 3 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4) b2_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ b0_3))
                                        · exact Or.inr (cyc7 0 2 3 8 1 6 7 (by decide) b0_2 w2.2 b3_8 (G.bsymm _ _ b1_8) b1_6 w6.2 (G.bsymm _ _ b0_7))
                                    · exact Or.inr (cyc7 0 1 6 5 2 8 3 (by decide) w0.2 b1_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ b2_5) b2_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ b0_3))
                                · exact Or.inr (cyc7 0 1 6 7 4 5 2 (by decide) w0.2 b1_6 w6.2 (G.bsymm _ _ b4_7) w4.2 (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
                            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                              · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                  · exact Or.inl (cyc7 0 4 8 7 3 2 6 (by decide) r0_4 r4_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r0_6))
                                  · exact Or.inr (cyc7 0 1 5 7 6 2 3 (by decide) w0.2 b1_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) w2.2 (G.bsymm _ _ b0_3))
                                · exact Or.inr (cyc7 0 1 2 5 7 6 3 (by decide) w0.2 b1_2 b2_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b3_6) (G.bsymm _ _ b0_3))
                              · exact Or.inr (cyc7 0 1 3 2 5 7 6 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                              · exact Or.inl (cyc7 2 3 7 5 4 8 6 (by decide) w2.1 r3_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r2_6))
                              · exact Or.inr (cyc7 0 1 3 8 7 6 2 (by decide) w0.2 b1_3 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) (G.bsymm _ _ b0_2))
                            · exact Or.inr (cyc7 0 1 3 8 7 5 2 (by decide) w0.2 b1_3 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b5_7) (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
                          · exact Or.inr (cyc7 1 2 3 8 7 4 5 (by decide) b1_2 w2.2 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b4_7) w4.2 (G.bsymm _ _ b1_5))
                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                    · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                        · exact Or.inl (cyc7 0 1 3 7 5 6 4 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ r5_7) r5_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                        · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                          · exact Or.inl (cyc7 2 3 7 5 6 4 8 (by decide) w2.1 r3_7 (G.rsymm _ _ r5_7) r5_6 (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r2_8))
                          · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                            · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                · exact Or.inl (cyc7 0 4 5 6 2 3 7 (by decide) r0_4 w4.1 r5_6 (G.rsymm _ _ r2_6) w2.1 r3_7 (G.rsymm _ _ r0_7))
                                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                  · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                    · exact Or.inl (cyc7 0 1 8 4 5 6 7 (by decide) w0.1 r1_8 (G.rsymm _ _ r4_8) w4.1 r5_6 w6.1 (G.rsymm _ _ r0_7))
                                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                                      · exact Or.inl (cyc7 0 3 7 6 5 8 4 (by decide) r0_3 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r5_6) r5_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r0_4))
                                      · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                        · exact Or.inl (cyc7 0 1 7 6 5 8 4 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r5_6) r5_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r0_4))
                                        · exact Or.inr (cyc7 0 1 7 6 2 8 3 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) b2_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ b0_3))
                                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                        · exact Or.inl (cyc7 0 4 3 2 5 6 7 (by decide) r0_4 (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_5 r5_6 w6.1 (G.rsymm _ _ r0_7))
                                        · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                          · exact Or.inl (cyc7 0 1 7 3 4 5 6 (by decide) w0.1 r1_7 (G.rsymm _ _ r3_7) r3_4 w4.1 r5_6 (G.rsymm _ _ r0_6))
                                          · exact Or.inr (cyc7 0 1 7 6 8 3 2 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                                      · exact Or.inr (cyc7 0 1 5 8 3 2 6 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b0_6))
                                    · exact Or.inr (cyc7 0 1 3 4 5 8 2 (by decide) w0.2 b1_3 b3_4 w4.2 b5_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                              · exact Or.inr (cyc7 1 2 8 6 7 4 5 (by decide) b1_2 b2_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b4_7) w4.2 (G.bsymm _ _ b1_5))
                            · exact Or.inr (cyc7 0 1 2 3 8 6 7 (by decide) w0.2 b1_2 w2.2 b3_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b0_7))
                      · exact Or.inr (cyc7 0 1 5 6 8 3 2 (by decide) w0.2 b1_5 b5_6 b6_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                    · exact Or.inr (cyc7 1 2 3 8 6 7 5 (by decide) b1_2 w2.2 b3_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ b1_5))
                · exact Or.inr (cyc7 0 1 5 4 8 3 2 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
          · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
              · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                · exact Or.inl (cyc7 0 1 7 3 6 4 5 (by decide) w0.1 r1_7 (G.rsymm _ _ r3_7) r3_6 (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r0_5))
                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                  · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                    · exact Or.inl (cyc7 0 1 7 3 6 4 8 (by decide) w0.1 r1_7 (G.rsymm _ _ r3_7) r3_6 (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r0_8))
                    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                        · exact Or.inl (cyc7 1 2 3 7 6 4 8 (by decide) r1_2 w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r1_8))
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                          · exact Or.inl (cyc7 1 7 3 2 6 4 8 (by decide) r1_7 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r1_8))
                          · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                            · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                              · exact Or.inl (cyc7 0 1 8 4 6 7 3 (by decide) w0.1 r1_8 (G.rsymm _ _ r4_8) r4_6 w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ r0_3))
                              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                  · exact Or.inl (cyc7 1 6 3 7 5 4 8 (by decide) r1_6 (G.rsymm _ _ r3_6) r3_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r1_8))
                                  · exact Or.inr (cyc7 0 3 2 6 1 5 4 (by decide) b0_3 (G.bsymm _ _ w2.2) b2_6 (G.bsymm _ _ b1_6) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                                · exact Or.inr (cyc7 0 1 2 6 7 5 4 (by decide) w0.2 b1_2 b2_6 w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                            · exact Or.inr (cyc7 0 1 2 6 7 4 5 (by decide) w0.2 b1_2 b2_6 w6.2 (G.bsymm _ _ b4_7) w4.2 (G.bsymm _ _ b0_5))
                      · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                          · exact Or.inl (cyc7 1 2 3 8 4 6 7 (by decide) r1_2 w2.1 r3_8 (G.rsymm _ _ r4_8) r4_6 w6.1 (G.rsymm _ _ r1_7))
                          · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                              · exact Or.inl (cyc7 0 1 7 3 8 4 6 (by decide) w0.1 r1_7 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r4_8) r4_6 (G.rsymm _ _ r0_6))
                              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                    · exact Or.inl (cyc7 2 5 4 8 3 6 7 (by decide) r2_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r3_8) r3_6 w6.1 (G.rsymm _ _ r2_7))
                                    · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                      · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                        · exact Or.inl (cyc7 1 6 4 8 3 2 7 (by decide) r1_6 (G.rsymm _ _ r4_6) r4_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ r1_7))
                                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                            · exact Or.inl (cyc7 2 3 6 8 4 5 7 (by decide) w2.1 r3_6 r6_8 (G.rsymm _ _ r4_8) w4.1 r5_7 (G.rsymm _ _ r2_7))
                                            · exact Or.inr (cyc7 0 4 5 2 1 6 8 (by decide) b0_4 w4.2 (G.bsymm _ _ b2_5) (G.bsymm _ _ b1_2) b1_6 b6_8 (G.bsymm _ _ b0_8))
                                          · exact Or.inr (cyc7 0 2 1 6 7 5 4 (by decide) b0_2 (G.bsymm _ _ b1_2) b1_6 w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                                      · exact Or.inr (cyc7 0 2 5 1 8 7 6 (by decide) b0_2 b2_5 (G.bsymm _ _ b1_5) b1_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                  · exact Or.inr (cyc7 0 4 5 1 2 7 6 (by decide) b0_4 w4.2 (G.bsymm _ _ b1_5) b1_2 b2_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                · exact Or.inr (cyc7 0 2 1 5 4 7 6 (by decide) b0_2 (G.bsymm _ _ b1_2) b1_5 (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                            · exact Or.inr (cyc7 0 2 3 4 5 1 8 (by decide) b0_2 w2.2 b3_4 w4.2 (G.bsymm _ _ b1_5) b1_8 (G.bsymm _ _ b0_8))
                        · exact Or.inr (cyc7 0 2 3 8 1 5 4 (by decide) b0_2 w2.2 b3_8 (G.bsymm _ _ b1_8) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                  · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                      · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                        · exact Or.inl (cyc7 1 7 3 6 4 5 8 (by decide) r1_7 (G.rsymm _ _ r3_7) r3_6 (G.rsymm _ _ r4_6) w4.1 r5_8 (G.rsymm _ _ r1_8))
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                          · exact Or.inl (cyc7 1 7 6 4 2 3 8 (by decide) r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r2_4) w2.1 r3_8 (G.rsymm _ _ r1_8))
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                              · exact Or.inl (cyc7 1 7 5 4 6 3 8 (by decide) r1_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r3_6) r3_8 (G.rsymm _ _ r1_8))
                              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                    · exact Or.inl (cyc7 1 7 4 6 2 3 8 (by decide) r1_7 (G.rsymm _ _ r4_7) r4_6 (G.rsymm _ _ r2_6) w2.1 r3_8 (G.rsymm _ _ r1_8))
                                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                      · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                        · exact Or.inl (cyc7 1 3 2 5 4 6 7 (by decide) r1_3 (G.rsymm _ _ w2.1) r2_5 (G.rsymm _ _ w4.1) r4_6 w6.1 (G.rsymm _ _ r1_7))
                                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                            · exact Or.inl (cyc7 0 1 7 8 3 2 6 (by decide) w0.1 r1_7 r7_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r0_6))
                                            · exact Or.inr (cyc7 0 1 5 7 8 4 2 (by decide) w0.2 b1_5 b5_7 b7_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b2_4) (G.bsymm _ _ b0_2))
                                          · exact Or.inr (cyc7 0 1 5 2 4 7 6 (by decide) w0.2 b1_5 (G.bsymm _ _ b2_5) b2_4 b4_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                      · exact Or.inr (cyc7 0 1 6 7 4 8 5 (by decide) w0.2 b1_6 w6.2 (G.bsymm _ _ b4_7) b4_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b0_5))
                                  · exact Or.inr (cyc7 0 1 5 7 6 8 4 (by decide) w0.2 b1_5 b5_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b0_4))
                                · exact Or.inr (cyc7 0 1 5 7 6 2 4 (by decide) w0.2 b1_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) b2_4 (G.bsymm _ _ b0_4))
                            · exact Or.inr (cyc7 0 1 3 2 4 8 5 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_4 b4_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b0_5))
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                          · exact Or.inl (cyc7 0 1 7 3 5 4 6 (by decide) w0.1 r1_7 (G.rsymm _ _ r3_7) r3_5 (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r0_6))
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                              · exact Or.inl (cyc7 2 3 5 4 6 7 8 (by decide) w2.1 r3_5 (G.rsymm _ _ w4.1) r4_6 w6.1 r7_8 (G.rsymm _ _ r2_8))
                              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                  · exact Or.inl (cyc7 2 3 8 7 5 4 6 (by decide) w2.1 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r2_6))
                                  · exact Or.inr (cyc7 0 1 5 4 8 2 6 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b2_8) b2_6 (G.bsymm _ _ b0_6))
                                · exact Or.inr (cyc7 0 1 8 4 5 7 6 (by decide) w0.2 b1_8 (G.bsymm _ _ b4_8) w4.2 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                            · exact Or.inr (cyc7 0 1 5 4 8 7 6 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                        · exact Or.inr (cyc7 0 1 8 4 5 3 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b4_8) w4.2 (G.bsymm _ _ b3_5) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                    · exact Or.inr (cyc7 0 1 5 4 8 3 2 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                  · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                    · exact Or.inl (cyc7 2 3 7 8 5 4 6 (by decide) w2.1 r3_7 r7_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r2_6))
                    · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                      · exact Or.inl (cyc7 2 3 7 6 4 5 8 (by decide) w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) w4.1 r5_8 (G.rsymm _ _ r2_8))
                      · exact Or.inr (cyc7 0 2 8 7 1 5 4 (by decide) b0_2 b2_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b1_7) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                  · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                    · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                        · exact Or.inl (cyc7 2 3 7 5 4 6 8 (by decide) w2.1 r3_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) r4_6 r6_8 (G.rsymm _ _ r2_8))
                        · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                              · exact Or.inl (cyc7 0 1 3 2 6 4 5 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r0_5))
                              · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                · exact Or.inl (cyc7 0 1 3 2 8 6 7 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r0_7))
                                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                  · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                    · exact Or.inl (cyc7 0 1 3 4 6 2 8 (by decide) w0.1 r1_3 r3_4 r4_6 (G.rsymm _ _ r2_6) r2_8 (G.rsymm _ _ r0_8))
                                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                      · exact Or.inl (cyc7 2 5 4 3 7 6 8 (by decide) r2_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r2_8))
                                      · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                                          · exact Or.inl (cyc7 1 2 8 3 7 6 4 (by decide) r1_2 r2_8 (G.rsymm _ _ r3_8) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r1_4))
                                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                            · exact Or.inl (cyc7 1 3 2 8 7 6 4 (by decide) r1_3 (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r4_6) (G.rsymm _ _ r1_4))
                                            · exact Or.inr (cyc7 0 2 1 7 8 5 4 (by decide) b0_2 (G.bsymm _ _ b1_2) b1_7 b7_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                          · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                            · exact Or.inl (cyc7 0 1 3 4 2 8 6 (by decide) w0.1 r1_3 r3_4 (G.rsymm _ _ r2_4) r2_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r0_6))
                                            · exact Or.inr (cyc7 0 2 5 4 1 7 6 (by decide) b0_2 b2_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b1_4) b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                          · exact Or.inr (cyc7 0 2 4 1 7 5 8 (by decide) b0_2 b2_4 (G.bsymm _ _ b1_4) b1_7 (G.bsymm _ _ b5_7) b5_8 (G.bsymm _ _ b0_8))
                                  · exact Or.inr (cyc7 0 1 7 5 4 3 2 (by decide) w0.2 b1_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                            · exact Or.inr (cyc7 0 2 3 1 7 5 4 (by decide) b0_2 w2.2 (G.bsymm _ _ b1_3) b1_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                          · exact Or.inr (cyc7 0 1 7 5 8 3 2 (by decide) w0.2 b1_7 (G.bsymm _ _ b5_7) b5_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                          · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                            · exact Or.inl (cyc7 0 1 3 2 6 4 5 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r4_6) w4.1 (G.rsymm _ _ r0_5))
                            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                · exact Or.inl (cyc7 0 1 3 2 6 7 8 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                                  · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                    · exact Or.inl (cyc7 1 3 2 6 4 7 8 (by decide) r1_3 (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r4_6) r4_7 r7_8 (G.rsymm _ _ r1_8))
                                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                      · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                        · exact Or.inl (cyc7 0 1 3 2 7 4 6 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ r4_7) r4_6 (G.rsymm _ _ r0_6))
                                        · exact Or.inr (cyc7 0 2 8 5 1 7 6 (by decide) b0_2 b2_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b1_5) b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                      · exact Or.inr (cyc7 0 1 5 4 3 2 8 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b0_8))
                                  · exact Or.inr (cyc7 0 1 7 2 8 5 4 (by decide) w0.2 b1_7 (G.bsymm _ _ b2_7) b2_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                              · exact Or.inr (cyc7 0 2 8 7 1 5 4 (by decide) b0_2 b2_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b1_7) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                          · exact Or.inr (cyc7 0 1 3 2 8 5 4 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                        · exact Or.inr (cyc7 0 1 7 4 5 8 2 (by decide) w0.2 b1_7 (G.bsymm _ _ b4_7) w4.2 b5_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                    · exact Or.inr (cyc7 0 1 7 6 8 5 4 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                · exact Or.inr (cyc7 0 2 6 7 1 5 4 (by decide) b0_2 b2_6 w6.2 (G.bsymm _ _ b1_7) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
              · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                  · exact Or.inl (cyc7 1 2 3 7 5 4 6 (by decide) r1_2 w2.1 r3_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r1_6))
                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                      · exact Or.inl (cyc7 0 1 6 4 5 7 3 (by decide) w0.1 r1_6 (G.rsymm _ _ r4_6) w4.1 r5_7 (G.rsymm _ _ r3_7) (G.rsymm _ _ r0_3))
                      · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                        · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                              · exact Or.inl (cyc7 1 3 2 6 4 5 7 (by decide) r1_3 (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r4_6) w4.1 r5_7 (G.rsymm _ _ r1_7))
                              · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                  · exact Or.inl (cyc7 1 6 2 8 5 4 7 (by decide) r1_6 (G.rsymm _ _ r2_6) r2_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ r1_7))
                                  · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                    · exact Or.inl (cyc7 1 6 2 3 8 5 7 (by decide) r1_6 (G.rsymm _ _ r2_6) w2.1 r3_8 (G.rsymm _ _ r5_8) r5_7 (G.rsymm _ _ r1_7))
                                    · exact Or.inr (cyc7 0 2 8 3 1 5 4 (by decide) b0_2 b2_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ b1_3) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                                · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                  · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                    · exact Or.inl (cyc7 2 3 7 4 5 6 8 (by decide) w2.1 r3_7 (G.rsymm _ _ r4_7) w4.1 r5_6 r6_8 (G.rsymm _ _ r2_8))
                                    · exact Or.inr (cyc7 0 1 3 2 8 5 4 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                                  · exact Or.inr (cyc7 0 1 3 6 8 5 4 (by decide) w0.2 b1_3 b3_6 b6_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                            · exact Or.inr (cyc7 0 3 6 2 1 5 4 (by decide) b0_3 b3_6 (G.bsymm _ _ b2_6) (G.bsymm _ _ b1_2) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                          · exact Or.inr (cyc7 0 3 6 7 1 5 4 (by decide) b0_3 b3_6 w6.2 (G.bsymm _ _ b1_7) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                        · exact Or.inr (cyc7 0 1 2 3 6 5 4 (by decide) w0.2 b1_2 w2.2 b3_6 (G.bsymm _ _ b5_6) (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                    · exact Or.inr (cyc7 0 1 2 3 6 7 4 (by decide) w0.2 b1_2 w2.2 b3_6 w6.2 (G.bsymm _ _ b4_7) (G.bsymm _ _ b0_4))
                · exact Or.inr (cyc7 0 2 3 6 1 5 4 (by decide) b0_2 w2.2 b3_6 (G.bsymm _ _ b1_6) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
              · exact Or.inr (cyc7 0 1 5 7 6 3 2 (by decide) w0.2 b1_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b3_6) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
          · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
            · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                  · exact Or.inl (cyc7 0 1 3 2 4 5 6 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_4 w4.1 r5_6 (G.rsymm _ _ r0_6))
                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                      · exact Or.inl (cyc7 0 1 3 2 5 4 6 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_5 (G.rsymm _ _ w4.1) r4_6 (G.rsymm _ _ r0_6))
                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                        · exact Or.inl (cyc7 0 1 3 5 4 6 7 (by decide) w0.1 r1_3 r3_5 (G.rsymm _ _ w4.1) r4_6 w6.1 (G.rsymm _ _ r0_7))
                        · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                          · exact Or.inl (cyc7 0 1 3 2 6 4 7 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r4_6) r4_7 (G.rsymm _ _ r0_7))
                          · exact Or.inr (cyc7 0 1 5 3 7 6 2 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) (G.bsymm _ _ b0_2))
                    · exact Or.inr (cyc7 0 1 5 4 2 3 7 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b2_4) w2.2 b3_7 (G.bsymm _ _ b0_7))
                · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                  · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                    · exact Or.inl (cyc7 0 1 2 7 4 5 6 (by decide) w0.1 r1_2 r2_7 (G.rsymm _ _ r4_7) w4.1 r5_6 (G.rsymm _ _ r0_6))
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                      · exact Or.inl (cyc7 0 3 2 7 4 5 6 (by decide) r0_3 (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ r4_7) w4.1 r5_6 (G.rsymm _ _ r0_6))
                      · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                        · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                          · exact Or.inl (cyc7 2 3 8 5 4 6 7 (by decide) w2.1 r3_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) r4_6 w6.1 (G.rsymm _ _ r2_7))
                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                            · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                              · exact Or.inl (cyc7 0 1 8 5 4 7 6 (by decide) w0.1 r1_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                              · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                  · exact Or.inl (cyc7 2 3 5 4 8 6 7 (by decide) w2.1 r3_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r2_7))
                                  · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                    · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                      · exact Or.inl (cyc7 0 6 2 7 4 5 8 (by decide) r0_6 (G.rsymm _ _ r2_6) r2_7 (G.rsymm _ _ r4_7) w4.1 r5_8 (G.rsymm _ _ r0_8))
                                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                        · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                          · exact Or.inl (cyc7 0 1 7 2 4 5 6 (by decide) w0.1 r1_7 (G.rsymm _ _ r2_7) r2_4 w4.1 r5_6 (G.rsymm _ _ r0_6))
                                          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                              · exact Or.inl (cyc7 0 4 2 7 5 8 6 (by decide) r0_4 (G.rsymm _ _ r2_4) r2_7 (G.rsymm _ _ r5_7) r5_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r0_6))
                                              · exact Or.inr (cyc7 0 2 1 5 7 3 8 (by decide) b0_2 (G.bsymm _ _ b1_2) b1_5 b5_7 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b0_8))
                                            · exact Or.inr (cyc7 0 2 1 7 3 5 4 (by decide) b0_2 (G.bsymm _ _ b1_2) b1_7 (G.bsymm _ _ b3_7) b3_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                                        · exact Or.inr (cyc7 0 1 2 4 5 3 8 (by decide) w0.2 b1_2 b2_4 w4.2 (G.bsymm _ _ b3_5) b3_8 (G.bsymm _ _ b0_8))
                                    · exact Or.inr (cyc7 0 1 5 3 7 6 2 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) (G.bsymm _ _ b0_2))
                                · exact Or.inr (cyc7 0 1 8 6 7 3 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                            · exact Or.inr (cyc7 0 1 5 4 8 3 2 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                        · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                              · exact Or.inl (cyc7 2 3 8 6 5 4 7 (by decide) w2.1 r3_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r5_6) (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ r2_7))
                              · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                                  · exact Or.inl (cyc7 0 1 4 2 7 8 6 (by decide) w0.1 r1_4 (G.rsymm _ _ r2_4) r2_7 r7_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r0_6))
                                  · exact Or.inr (cyc7 0 1 4 5 8 3 2 (by decide) w0.2 b1_4 w4.2 b5_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                                · exact Or.inr (cyc7 0 1 2 4 5 8 3 (by decide) w0.2 b1_2 b2_4 w4.2 b5_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ b0_3))
                            · exact Or.inr (cyc7 0 1 5 8 6 7 3 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ b0_3))
                          · exact Or.inr (cyc7 0 1 5 8 7 3 2 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                    · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                      · exact Or.inl (cyc7 0 1 2 3 4 5 6 (by decide) w0.1 r1_2 w2.1 r3_4 w4.1 r5_6 (G.rsymm _ _ r0_6))
                      · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                        · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                          · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                            · exact Or.inl (cyc7 0 1 8 5 4 7 6 (by decide) w0.1 r1_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                              · exact Or.inl (cyc7 0 4 3 2 8 5 6 (by decide) r0_4 (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r5_8) r5_6 (G.rsymm _ _ r0_6))
                              · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                  · exact Or.inl (cyc7 0 4 3 2 5 8 6 (by decide) r0_4 (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_5 r5_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r0_6))
                                  · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                      · exact Or.inl (cyc7 0 1 7 4 5 8 6 (by decide) w0.1 r1_7 (G.rsymm _ _ r4_7) w4.1 r5_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r0_6))
                                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                          · exact Or.inl (cyc7 0 3 5 8 4 7 6 (by decide) r0_3 r3_5 r5_8 (G.rsymm _ _ r4_8) r4_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                            · exact Or.inl (cyc7 0 3 4 5 8 7 6 (by decide) r0_3 r3_4 w4.1 r5_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                            · exact Or.inr (cyc7 0 1 5 3 7 8 2 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) b3_7 b7_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                                        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                            · exact Or.inl (cyc7 0 4 3 2 6 8 5 (by decide) r0_4 (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_6 r6_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r0_5))
                                            · exact Or.inr (cyc7 0 1 5 2 6 7 3 (by decide) w0.2 b1_5 (G.bsymm _ _ b2_5) b2_6 w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ b0_3))
                                          · exact Or.inr (cyc7 0 3 7 1 8 2 5 (by decide) b0_3 b3_7 (G.bsymm _ _ b1_7) b1_8 (G.bsymm _ _ b2_8) b2_5 (G.bsymm _ _ b0_5))
                                    · exact Or.inr (cyc7 1 3 7 2 5 4 8 (by decide) b1_3 b3_7 (G.bsymm _ _ b2_7) b2_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b1_8))
                                · exact Or.inr (cyc7 0 1 3 7 6 8 2 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                              · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                · exact Or.inl (cyc7 0 4 3 2 8 7 6 (by decide) r0_4 (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                    · exact Or.inl (cyc7 0 6 5 4 3 8 7 (by decide) r0_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r0_7))
                                    · exact Or.inr (cyc7 0 1 5 8 2 3 7 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b2_8) w2.2 b3_7 (G.bsymm _ _ b0_7))
                                  · exact Or.inr (cyc7 0 1 5 8 3 7 2 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b3_8) b3_7 (G.bsymm _ _ b2_7) (G.bsymm _ _ b0_2))
                              · exact Or.inr (cyc7 0 1 5 8 7 3 2 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                            · exact Or.inr (cyc7 0 1 5 8 6 7 2 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b2_7) (G.bsymm _ _ b0_2))
                        · exact Or.inr (cyc7 0 2 7 3 1 5 4 (by decide) b0_2 b2_7 (G.bsymm _ _ b3_7) (G.bsymm _ _ b1_3) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                    · exact Or.inr (cyc7 0 1 5 4 3 7 2 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) b3_7 (G.bsymm _ _ b2_7) (G.bsymm _ _ b0_2))
              · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                  · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                    · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                      · exact Or.inl (cyc7 0 1 7 4 5 2 3 (by decide) w0.1 r1_7 (G.rsymm _ _ r4_7) w4.1 (G.rsymm _ _ r2_5) w2.1 (G.rsymm _ _ r0_3))
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                        · exact Or.inl (cyc7 1 3 2 5 4 6 7 (by decide) r1_3 (G.rsymm _ _ w2.1) r2_5 (G.rsymm _ _ w4.1) r4_6 w6.1 (G.rsymm _ _ r1_7))
                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                          · exact Or.inl (cyc7 1 2 3 4 5 6 7 (by decide) r1_2 w2.1 r3_4 w4.1 r5_6 w6.1 (G.rsymm _ _ r1_7))
                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                              · exact Or.inl (cyc7 0 1 7 5 2 3 4 (by decide) w0.1 r1_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ r2_5) w2.1 r3_4 (G.rsymm _ _ r0_4))
                              · exact Or.inr (cyc7 0 4 5 1 3 7 6 (by decide) b0_4 w4.2 (G.bsymm _ _ b1_5) b1_3 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                            · exact Or.inr (cyc7 0 2 3 1 5 7 6 (by decide) b0_2 w2.2 (G.bsymm _ _ b1_3) b1_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                        · exact Or.inl (cyc7 0 1 2 5 6 7 4 (by decide) w0.1 r1_2 r2_5 r5_6 w6.1 (G.rsymm _ _ r4_7) (G.rsymm _ _ r0_4))
                        · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                            · exact Or.inl (cyc7 0 1 3 2 5 6 4 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_5 r5_6 (G.rsymm _ _ r4_6) (G.rsymm _ _ r0_4))
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                              · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                · exact Or.inl (cyc7 2 3 4 5 6 7 8 (by decide) w2.1 r3_4 w4.1 r5_6 w6.1 r7_8 (G.rsymm _ _ r2_8))
                                · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                  · exact Or.inl (cyc7 2 3 5 4 7 6 8 (by decide) w2.1 r3_5 (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r2_8))
                                  · exact Or.inr (cyc7 0 1 2 3 7 8 6 (by decide) w0.2 b1_2 w2.2 b3_7 b7_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
                              · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                  · exact Or.inl (cyc7 2 3 8 6 7 4 5 (by decide) w2.1 r3_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r4_7) w4.1 (G.rsymm _ _ r2_5))
                                  · exact Or.inr (cyc7 0 1 2 8 3 7 6 (by decide) w0.2 b1_2 b2_8 (G.bsymm _ _ b3_8) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                                · exact Or.inr (cyc7 0 1 3 7 6 8 2 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                          · exact Or.inr (cyc7 0 2 1 5 3 7 6 (by decide) b0_2 (G.bsymm _ _ b1_2) b1_5 (G.bsymm _ _ b3_5) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                      · exact Or.inr (cyc7 0 2 3 7 1 5 4 (by decide) b0_2 w2.2 b3_7 (G.bsymm _ _ b1_7) b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                  · exact Or.inr (cyc7 0 1 5 2 3 7 6 (by decide) w0.2 b1_5 (G.bsymm _ _ b2_5) w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                · exact Or.inr (cyc7 0 1 5 4 3 7 6 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
            · exact Or.inr (cyc7 0 1 5 6 7 3 2 (by decide) w0.2 b1_5 b5_6 w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
          · exact Or.inr (cyc7 0 1 5 4 7 3 2 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
    · rcases G.cover 1 5 (by decide) (by decide) (by decide) with r1_5|b1_5
      · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r3_7|b3_7
        · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
            · exact Or.inl (cyc7 0 1 5 4 2 3 7 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4) w2.1 r3_7 (G.rsymm _ _ r0_7))
            · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
              · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                · exact Or.inl (cyc7 0 1 5 2 3 6 7 (by decide) w0.1 r1_5 (G.rsymm _ _ r2_5) w2.1 r3_6 w6.1 (G.rsymm _ _ r0_7))
                · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                  · exact Or.inl (cyc7 0 1 4 5 2 3 7 (by decide) w0.1 r1_4 w4.1 (G.rsymm _ _ r2_5) w2.1 r3_7 (G.rsymm _ _ r0_7))
                  · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                      · exact Or.inl (cyc7 0 1 6 5 2 3 7 (by decide) w0.1 r1_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ r2_5) w2.1 r3_7 (G.rsymm _ _ r0_7))
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                        · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                            · exact Or.inl (cyc7 0 1 5 6 7 3 8 (by decide) w0.1 r1_5 r5_6 w6.1 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r0_8))
                            · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                              · exact Or.inl (cyc7 0 1 8 3 7 6 5 (by decide) w0.1 r1_8 (G.rsymm _ _ r3_8) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r5_6) (G.rsymm _ _ r0_5))
                              · exact Or.inr (cyc7 0 2 3 6 4 1 8 (by decide) b0_2 w2.2 b3_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b1_4) b1_8 (G.bsymm _ _ b0_8))
                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                              · exact Or.inl (cyc7 0 1 5 2 3 7 8 (by decide) w0.1 r1_5 (G.rsymm _ _ r2_5) w2.1 r3_7 r7_8 (G.rsymm _ _ r0_8))
                              · exact Or.inr (cyc7 0 1 6 7 8 3 2 (by decide) w0.2 b1_6 w6.2 b7_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                            · exact Or.inr (cyc7 0 1 6 4 2 3 8 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b2_4) w2.2 b3_8 (G.bsymm _ _ b0_8))
                        · exact Or.inr (cyc7 0 1 6 3 2 4 5 (by decide) w0.2 b1_6 (G.bsymm _ _ b3_6) (G.bsymm _ _ w2.2) b2_4 w4.2 (G.bsymm _ _ b0_5))
                    · exact Or.inr (cyc7 0 1 4 5 6 3 2 (by decide) w0.2 b1_4 w4.2 b5_6 (G.bsymm _ _ b3_6) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
              · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                      · exact Or.inl (cyc7 0 1 5 4 3 7 6 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                        · exact Or.inl (cyc7 0 1 5 4 3 2 7 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ r0_7))
                        · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                            · exact Or.inl (cyc7 0 1 5 8 4 3 7 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r3_4) r3_7 (G.rsymm _ _ r0_7))
                            · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                              · exact Or.inl (cyc7 0 1 8 5 4 3 7 (by decide) w0.1 r1_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) r3_7 (G.rsymm _ _ r0_7))
                              · exact Or.inr (cyc7 0 1 8 4 2 7 6 (by decide) w0.2 b1_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b2_4) b2_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                              · exact Or.inl (cyc7 0 1 5 4 3 8 7 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r0_7))
                              · exact Or.inr (cyc7 0 2 3 8 5 4 6 (by decide) b0_2 w2.2 b3_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b0_6))
                            · exact Or.inr (cyc7 0 2 4 5 8 7 6 (by decide) b0_2 b2_4 w4.2 b5_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                    · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                      · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                        · exact Or.inl (cyc7 0 1 6 7 3 2 8 (by decide) w0.1 r1_6 w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r0_8))
                        · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                            · exact Or.inl (cyc7 0 1 5 4 8 3 7 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r3_8) r3_7 (G.rsymm _ _ r0_7))
                            · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                              · exact Or.inl (cyc7 0 7 6 1 5 3 8 (by decide) r0_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r1_6) r1_5 (G.rsymm _ _ r3_5) r3_8 (G.rsymm _ _ r0_8))
                              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                  · exact Or.inl (cyc7 0 1 7 6 2 3 8 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) w2.1 r3_8 (G.rsymm _ _ r0_8))
                                  · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                      · exact Or.inl (cyc7 0 4 5 1 6 7 8 (by decide) r0_4 w4.1 (G.rsymm _ _ r1_5) r1_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                          · exact Or.inl (cyc7 0 1 5 7 6 3 8 (by decide) w0.1 r1_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r3_6) r3_8 (G.rsymm _ _ r0_8))
                                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                                              · exact Or.inl (cyc7 0 5 1 6 7 3 8 (by decide) r0_5 (G.rsymm _ _ r1_5) r1_6 w6.1 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r0_8))
                                              · exact Or.inr (cyc7 0 2 8 4 6 3 5 (by decide) b0_2 b2_8 (G.bsymm _ _ b4_8) b4_6 (G.bsymm _ _ b3_6) b3_5 (G.bsymm _ _ b0_5))
                                            · exact Or.inr (cyc7 0 1 3 5 2 6 4 (by decide) w0.2 b1_3 b3_5 (G.bsymm _ _ b2_5) b2_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                                        · exact Or.inr (cyc7 0 2 3 5 7 6 4 (by decide) b0_2 w2.2 b3_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                                    · exact Or.inr (cyc7 2 3 5 4 6 7 8 (by decide) w2.2 b3_5 (G.bsymm _ _ w4.2) b4_6 w6.2 b7_8 (G.bsymm _ _ b2_8))
                                · exact Or.inr (cyc7 0 1 8 4 3 5 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b4_8) (G.bsymm _ _ b3_4) b3_5 (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                              · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                · exact Or.inl (cyc7 0 1 5 3 7 6 8 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r0_8))
                                · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                  · exact Or.inl (cyc7 0 4 5 1 6 7 8 (by decide) r0_4 w4.1 (G.rsymm _ _ r1_5) r1_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                                  · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                    · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                      · exact Or.inl (cyc7 0 1 6 2 3 7 8 (by decide) w0.1 r1_6 (G.rsymm _ _ r2_6) w2.1 r3_7 r7_8 (G.rsymm _ _ r0_8))
                                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                            · exact Or.inl (cyc7 0 1 3 7 5 4 8 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r0_8))
                                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                                              · exact Or.inl (cyc7 0 5 1 3 7 6 8 (by decide) r0_5 (G.rsymm _ _ r1_5) r1_3 r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r0_8))
                                              · exact Or.inr (cyc7 0 2 6 4 8 3 5 (by decide) b0_2 b2_6 (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b3_8) b3_5 (G.bsymm _ _ b0_5))
                                          · exact Or.inr (cyc7 0 1 3 5 2 6 4 (by decide) w0.2 b1_3 b3_5 (G.bsymm _ _ b2_5) b2_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                                        · exact Or.inr (cyc7 0 2 3 5 7 6 4 (by decide) b0_2 w2.2 b3_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                                    · exact Or.inr (cyc7 0 1 8 2 3 5 4 (by decide) w0.2 b1_8 (G.bsymm _ _ b2_8) w2.2 b3_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b0_4))
                              · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                    · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                      · exact Or.inl (cyc7 0 1 5 4 8 7 6 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                        · exact Or.inl (cyc7 0 6 1 5 3 7 8 (by decide) r0_6 (G.rsymm _ _ r1_6) r1_5 (G.rsymm _ _ r3_5) r3_7 r7_8 (G.rsymm _ _ r0_8))
                                        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                          · exact Or.inl (cyc7 0 4 5 1 6 7 8 (by decide) r0_4 w4.1 (G.rsymm _ _ r1_5) r1_6 w6.1 r7_8 (G.rsymm _ _ r0_8))
                                          · exact Or.inr (cyc7 0 2 5 3 8 6 4 (by decide) b0_2 b2_5 (G.bsymm _ _ b3_5) b3_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                                    · exact Or.inr (cyc7 0 2 5 4 3 8 6 (by decide) b0_2 b2_5 (G.bsymm _ _ w4.2) (G.bsymm _ _ b3_4) b3_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
                                  · exact Or.inr (cyc7 0 1 8 3 4 5 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b3_8) b3_4 w4.2 (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
                                · exact Or.inr (cyc7 2 3 4 5 7 6 8 (by decide) w2.2 b3_4 w4.2 b5_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b2_8))
                            · exact Or.inr (cyc7 2 3 8 7 6 4 5 (by decide) w2.2 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b2_5))
                      · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                        · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                          · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                            · exact Or.inl (cyc7 0 1 5 4 8 6 7 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r0_7))
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                · exact Or.inl (cyc7 0 1 6 7 8 5 4 (by decide) w0.1 r1_6 w6.1 r7_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                  · exact Or.inl (cyc7 0 1 5 8 2 3 7 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r2_8) w2.1 r3_7 (G.rsymm _ _ r0_7))
                                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                    · exact Or.inl (cyc7 0 1 5 8 6 3 7 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r3_6) r3_7 (G.rsymm _ _ r0_7))
                                    · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                                        · exact Or.inl (cyc7 0 1 3 7 6 8 5 (by decide) w0.1 r1_3 r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r0_5))
                                        · exact Or.inr (cyc7 0 5 2 3 6 4 8 (by decide) b0_5 (G.bsymm _ _ b2_5) w2.2 b3_6 (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b0_8))
                                      · exact Or.inr (cyc7 0 1 3 2 5 4 8 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b0_8))
                              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                  · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                    · exact Or.inl (cyc7 0 1 3 2 8 6 7 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r0_7))
                                    · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                      · exact Or.inl (cyc7 0 1 5 3 7 8 6 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) r3_7 r7_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r0_6))
                                      · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                                        · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                                          · exact Or.inl (cyc7 0 1 4 5 6 8 7 (by decide) w0.1 r1_4 w4.1 r5_6 r6_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r0_7))
                                          · exact Or.inr (cyc7 0 2 3 4 6 5 8 (by decide) b0_2 w2.2 b3_4 b4_6 (G.bsymm _ _ b5_6) b5_8 (G.bsymm _ _ b0_8))
                                        · exact Or.inr (cyc7 0 1 4 2 3 5 8 (by decide) w0.2 b1_4 (G.bsymm _ _ b2_4) w2.2 b3_5 b5_8 (G.bsymm _ _ b0_8))
                                  · exact Or.inr (cyc7 0 6 4 3 2 5 8 (by decide) b0_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_5 b5_8 (G.bsymm _ _ b0_8))
                                · exact Or.inr (cyc7 0 1 3 2 4 5 8 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_4 w4.2 b5_8 (G.bsymm _ _ b0_8))
                          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                · exact Or.inl (cyc7 0 1 2 3 5 4 7 (by decide) w0.1 r1_2 w2.1 r3_5 (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ r0_7))
                                · exact Or.inr (cyc7 0 2 3 4 7 6 8 (by decide) b0_2 w2.2 b3_4 b4_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b0_8))
                              · exact Or.inr (cyc7 0 1 2 3 4 6 8 (by decide) w0.2 b1_2 w2.2 b3_4 b4_6 b6_8 (G.bsymm _ _ b0_8))
                            · exact Or.inr (cyc7 0 2 3 5 4 6 8 (by decide) b0_2 w2.2 b3_5 (G.bsymm _ _ w4.2) b4_6 b6_8 (G.bsymm _ _ b0_8))
                        · exact Or.inr (cyc7 0 2 3 4 6 7 8 (by decide) b0_2 w2.2 b3_4 b4_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                  · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                    · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                      · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                          · exact Or.inl (cyc7 0 1 5 3 7 4 8 (by decide) w0.1 r1_5 (G.rsymm _ _ r3_5) r3_7 (G.rsymm _ _ r4_7) r4_8 (G.rsymm _ _ r0_8))
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                            · exact Or.inl (cyc7 0 1 5 4 7 3 8 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r0_8))
                            · exact Or.inr (cyc7 0 1 6 4 8 3 2 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                        · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                          · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                            · exact Or.inl (cyc7 0 1 5 8 2 3 7 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r2_8) w2.1 r3_7 (G.rsymm _ _ r0_7))
                            · exact Or.inr (cyc7 0 1 6 4 5 2 8 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b2_5) b2_8 (G.bsymm _ _ b0_8))
                          · exact Or.inr (cyc7 0 1 6 4 2 5 8 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b2_4) b2_5 b5_8 (G.bsymm _ _ b0_8))
                      · exact Or.inr (cyc7 0 1 6 7 4 5 2 (by decide) w0.2 b1_6 w6.2 (G.bsymm _ _ b4_7) w4.2 (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
                    · exact Or.inr (cyc7 0 1 6 4 5 3 2 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b3_5) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                · exact Or.inr (cyc7 0 1 7 6 4 5 2 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
          · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
            · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
              · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                · exact Or.inl (cyc7 0 1 5 4 3 7 6 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                  · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                    · exact Or.inl (cyc7 1 5 4 2 3 7 6 (by decide) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4) w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r1_6))
                    · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                      · exact Or.inl (cyc7 0 1 6 7 3 4 5 (by decide) w0.1 r1_6 w6.1 (G.rsymm _ _ r3_7) r3_4 w4.1 (G.rsymm _ _ r0_5))
                      · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                          · exact Or.inl (cyc7 1 5 3 4 8 7 6 (by decide) r1_5 (G.rsymm _ _ r3_5) r3_4 r4_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r1_6))
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                            · exact Or.inl (cyc7 1 5 4 3 8 7 6 (by decide) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r1_6))
                            · exact Or.inr (cyc7 0 2 3 8 4 6 7 (by decide) b0_2 w2.2 b3_8 (G.bsymm _ _ b4_8) b4_6 w6.2 (G.bsymm _ _ b0_7))
                        · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                          · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                            · exact Or.inl (cyc7 1 5 8 2 3 7 6 (by decide) r1_5 r5_8 (G.rsymm _ _ r2_8) w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r1_6))
                            · exact Or.inr (cyc7 0 2 8 7 6 4 5 (by decide) b0_2 b2_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b0_5))
                          · exact Or.inr (cyc7 0 2 4 5 8 7 6 (by decide) b0_2 b2_4 w4.2 b5_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                      · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                        · exact Or.inl (cyc7 1 5 2 3 7 6 8 (by decide) r1_5 (G.rsymm _ _ r2_5) w2.1 r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r1_8))
                        · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                          · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                            · exact Or.inl (cyc7 1 5 2 4 3 7 8 (by decide) r1_5 (G.rsymm _ _ r2_5) r2_4 (G.rsymm _ _ r3_4) r3_7 r7_8 (G.rsymm _ _ r1_8))
                            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                              · exact Or.inl (cyc7 0 1 8 7 3 2 5 (by decide) w0.1 r1_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r3_7) (G.rsymm _ _ w2.1) r2_5 (G.rsymm _ _ r0_5))
                              · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                                · exact Or.inl (cyc7 1 5 2 3 6 7 8 (by decide) r1_5 (G.rsymm _ _ r2_5) w2.1 r3_6 w6.1 r7_8 (G.rsymm _ _ r1_8))
                                · exact Or.inr (cyc7 0 1 6 3 2 4 5 (by decide) w0.2 b1_6 (G.bsymm _ _ b3_6) (G.bsymm _ _ w2.2) b2_4 w4.2 (G.bsymm _ _ b0_5))
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                · exact Or.inl (cyc7 0 1 5 2 8 3 4 (by decide) w0.1 r1_5 (G.rsymm _ _ r2_5) r2_8 (G.rsymm _ _ r3_8) r3_4 (G.rsymm _ _ r0_4))
                                · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                  · exact Or.inl (cyc7 1 7 3 4 5 2 8 (by decide) r1_7 (G.rsymm _ _ r3_7) r3_4 w4.1 (G.rsymm _ _ r2_5) r2_8 (G.rsymm _ _ r1_8))
                                  · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                    · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                                        · exact Or.inl (cyc7 0 1 5 4 2 8 3 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4) r2_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ r0_3))
                                        · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                                          · exact Or.inl (cyc7 1 5 4 2 7 3 8 (by decide) r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4) r2_7 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r1_8))
                                          · exact Or.inr (cyc7 0 1 6 8 7 2 3 (by decide) w0.2 b1_6 b6_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b2_7) w2.2 (G.bsymm _ _ b0_3))
                                      · exact Or.inr (cyc7 0 1 7 8 6 4 2 (by decide) w0.2 b1_7 b7_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b4_6) (G.bsymm _ _ b2_4) (G.bsymm _ _ b0_2))
                                    · exact Or.inr (cyc7 0 1 6 4 5 8 7 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) w4.2 b5_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b0_7))
                              · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                  · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                    · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                      · exact Or.inl (cyc7 0 1 5 2 3 7 4 (by decide) w0.1 r1_5 (G.rsymm _ _ r2_5) w2.1 r3_7 (G.rsymm _ _ r4_7) (G.rsymm _ _ r0_4))
                                      · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                                        · exact Or.inl (cyc7 1 2 3 7 4 5 8 (by decide) r1_2 w2.1 r3_7 (G.rsymm _ _ r4_7) w4.1 r5_8 (G.rsymm _ _ r1_8))
                                        · exact Or.inr (cyc7 0 1 2 8 7 6 4 (by decide) w0.2 b1_2 b2_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                                    · exact Or.inr (cyc7 0 1 6 4 7 8 2 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) b4_7 b7_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                                  · exact Or.inr (cyc7 0 1 6 4 5 8 2 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) w4.2 b5_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                                · exact Or.inr (cyc7 0 1 3 2 8 6 7 (by decide) w0.2 b1_3 (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b6_8) w6.2 (G.bsymm _ _ b0_7))
                            · exact Or.inr (cyc7 0 1 6 7 8 3 2 (by decide) w0.2 b1_6 w6.2 b7_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                      · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                            · exact Or.inl (cyc7 2 3 7 6 8 4 5 (by decide) w2.1 r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r4_8) w4.1 (G.rsymm _ _ r2_5))
                            · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                · exact Or.inl (cyc7 2 3 4 5 8 7 6 (by decide) w2.1 r3_4 w4.1 r5_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6))
                                · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                  · exact Or.inl (cyc7 0 1 5 2 3 4 8 (by decide) w0.1 r1_5 (G.rsymm _ _ r2_5) w2.1 r3_4 r4_8 (G.rsymm _ _ r0_8))
                                  · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                                    · exact Or.inl (cyc7 1 5 2 3 4 8 7 (by decide) r1_5 (G.rsymm _ _ r2_5) w2.1 r3_4 r4_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r1_7))
                                    · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                          · exact Or.inl (cyc7 1 3 7 8 4 2 5 (by decide) r1_3 r3_7 r7_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r2_4) r2_5 (G.rsymm _ _ r1_5))
                                          · exact Or.inr (cyc7 0 2 3 1 7 6 8 (by decide) b0_2 w2.2 (G.bsymm _ _ b1_3) b1_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b0_8))
                                        · exact Or.inr (cyc7 0 2 4 6 7 1 8 (by decide) b0_2 b2_4 b4_6 w6.2 (G.bsymm _ _ b1_7) b1_8 (G.bsymm _ _ b0_8))
                                      · exact Or.inr (cyc7 0 1 7 6 2 3 8 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) w2.2 b3_8 (G.bsymm _ _ b0_8))
                              · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                  · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                    · exact Or.inl (cyc7 0 1 3 2 4 5 8 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_4 w4.1 r5_8 (G.rsymm _ _ r0_8))
                                    · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                        · exact Or.inl (cyc7 1 3 4 2 6 7 5 (by decide) r1_3 r3_4 (G.rsymm _ _ r2_4) r2_6 w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ r1_5))
                                        · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                          · exact Or.inl (cyc7 0 1 3 2 5 8 4 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_5 r5_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r0_4))
                                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                                              · exact Or.inl (cyc7 1 2 4 8 3 7 5 (by decide) r1_2 r2_4 r4_8 (G.rsymm _ _ r3_8) r3_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ r1_5))
                                              · exact Or.inr (cyc7 0 2 1 8 7 6 4 (by decide) b0_2 (G.bsymm _ _ b1_2) b1_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                                            · exact Or.inr (cyc7 0 1 6 2 3 8 7 (by decide) w0.2 b1_6 (G.bsymm _ _ b2_6) w2.2 b3_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b0_7))
                                      · exact Or.inr (cyc7 0 1 6 4 5 7 8 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) w4.2 b5_7 b7_8 (G.bsymm _ _ b0_8))
                                  · exact Or.inr (cyc7 0 2 3 1 6 8 7 (by decide) b0_2 w2.2 (G.bsymm _ _ b1_3) b1_6 b6_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b0_7))
                                · exact Or.inr (cyc7 0 1 8 7 6 4 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b2_4) (G.bsymm _ _ b0_2))
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                            · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                · exact Or.inl (cyc7 0 1 5 2 4 3 8 (by decide) w0.1 r1_5 (G.rsymm _ _ r2_5) r2_4 (G.rsymm _ _ r3_4) r3_8 (G.rsymm _ _ r0_8))
                                · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                  · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                    · exact Or.inl (cyc7 2 3 7 6 8 5 4 (by decide) w2.1 r3_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4))
                                    · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                        · exact Or.inl (cyc7 1 3 4 2 6 7 5 (by decide) r1_3 r3_4 (G.rsymm _ _ r2_4) r2_6 w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ r1_5))
                                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                            · exact Or.inl (cyc7 0 1 3 2 5 7 4 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_5 r5_7 (G.rsymm _ _ r4_7) (G.rsymm _ _ r0_4))
                                            · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                                              · exact Or.inl (cyc7 1 2 4 7 3 8 5 (by decide) r1_2 r2_4 r4_7 (G.rsymm _ _ r3_7) r3_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r1_5))
                                              · exact Or.inr (cyc7 0 2 1 8 4 6 7 (by decide) b0_2 (G.bsymm _ _ b1_2) b1_8 (G.bsymm _ _ b4_8) b4_6 w6.2 (G.bsymm _ _ b0_7))
                                          · exact Or.inr (cyc7 0 1 8 4 7 6 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b4_8) b4_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) (G.bsymm _ _ b0_2))
                                      · exact Or.inr (cyc7 0 2 3 1 6 4 8 (by decide) b0_2 w2.2 (G.bsymm _ _ b1_3) b1_6 (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b0_8))
                                  · exact Or.inr (cyc7 0 1 6 7 5 4 8 (by decide) w0.2 b1_6 w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b0_8))
                              · exact Or.inr (cyc7 0 2 4 8 1 6 7 (by decide) b0_2 b2_4 b4_8 (G.bsymm _ _ b1_8) b1_6 w6.2 (G.bsymm _ _ b0_7))
                            · exact Or.inr (cyc7 0 1 6 4 8 3 2 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                        · exact Or.inr (cyc7 0 1 8 5 4 6 7 (by decide) w0.2 b1_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ w4.2) b4_6 w6.2 (G.bsymm _ _ b0_7))
                    · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
                      · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                            · exact Or.inl (cyc7 0 1 7 3 5 4 8 (by decide) w0.1 r1_7 (G.rsymm _ _ r3_7) r3_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r0_8))
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                              · exact Or.inl (cyc7 0 1 5 4 8 2 3 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r2_8) w2.1 (G.rsymm _ _ r0_3))
                              · exact Or.inr (cyc7 0 1 6 4 5 2 8 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b2_5) b2_8 (G.bsymm _ _ b0_8))
                          · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                            · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                              · exact Or.inl (cyc7 0 1 5 8 6 7 3 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r3_7) (G.rsymm _ _ r0_3))
                              · exact Or.inr (cyc7 0 1 6 8 4 5 2 (by decide) w0.2 b1_6 b6_8 (G.bsymm _ _ b4_8) w4.2 (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
                            · exact Or.inr (cyc7 0 1 6 4 8 5 2 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
                        · exact Or.inr (cyc7 0 1 6 4 5 2 3 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b2_5) w2.2 (G.bsymm _ _ b0_3))
                      · exact Or.inr (cyc7 0 1 7 6 4 5 2 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
              · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                  · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                    · exact Or.inl (cyc7 1 2 3 7 6 5 4 (by decide) r1_2 w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r5_6) (G.rsymm _ _ w4.1) (G.rsymm _ _ r1_4))
                    · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                      · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                        · exact Or.inl (cyc7 1 2 3 5 4 7 6 (by decide) r1_2 w2.1 r3_5 (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r1_6))
                        · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · exact Or.inl (cyc7 1 2 8 7 3 5 6 (by decide) r1_2 r2_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r3_7) r3_5 r5_6 (G.rsymm _ _ r1_6))
                            · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                              · exact Or.inl (cyc7 0 1 6 5 3 2 8 (by decide) w0.1 r1_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ r3_5) (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r0_8))
                              · exact Or.inr (cyc7 0 2 3 4 6 7 8 (by decide) b0_2 w2.2 b3_4 b4_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                              · exact Or.inl (cyc7 1 2 3 7 8 6 5 (by decide) r1_2 w2.1 r3_7 r7_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r5_6) (G.rsymm _ _ r1_5))
                              · exact Or.inr (cyc7 0 1 4 7 6 8 2 (by decide) w0.2 b1_4 b4_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                            · exact Or.inr (cyc7 0 1 4 3 2 8 7 (by decide) w0.2 b1_4 (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) b2_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ b0_7))
                      · exact Or.inr (cyc7 0 2 3 4 1 6 7 (by decide) b0_2 w2.2 b3_4 (G.bsymm _ _ b1_4) b1_6 w6.2 (G.bsymm _ _ b0_7))
                  · exact Or.inr (cyc7 0 2 3 4 5 6 7 (by decide) b0_2 w2.2 b3_4 w4.2 b5_6 w6.2 (G.bsymm _ _ b0_7))
                · exact Or.inr (cyc7 0 1 2 3 4 6 7 (by decide) w0.2 b1_2 w2.2 b3_4 b4_6 w6.2 (G.bsymm _ _ b0_7))
            · exact Or.inr (cyc7 0 2 3 5 4 6 7 (by decide) b0_2 w2.2 b3_5 (G.bsymm _ _ w4.2) b4_6 w6.2 (G.bsymm _ _ b0_7))
        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
          · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
              · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                  · exact Or.inl (cyc7 0 1 7 6 2 3 5 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r2_6) w2.1 r3_5 (G.rsymm _ _ r0_5))
                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                    · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                      · exact Or.inl (cyc7 0 1 4 3 2 6 7 (by decide) w0.1 r1_4 (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_6 w6.1 (G.rsymm _ _ r0_7))
                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                        · exact Or.inl (cyc7 0 1 5 4 2 6 7 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4) r2_6 w6.1 (G.rsymm _ _ r0_7))
                        · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                          · exact Or.inl (cyc7 0 5 1 3 2 6 7 (by decide) r0_5 (G.rsymm _ _ r1_5) r1_3 (G.rsymm _ _ w2.1) r2_6 w6.1 (G.rsymm _ _ r0_7))
                          · exact Or.inr (cyc7 0 1 3 7 6 4 2 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b2_4) (G.bsymm _ _ b0_2))
                    · exact Or.inr (cyc7 0 2 3 5 4 6 7 (by decide) b0_2 w2.2 b3_5 (G.bsymm _ _ w4.2) b4_6 w6.2 (G.bsymm _ _ b0_7))
                · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                  · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                    · exact Or.inl (cyc7 0 3 6 7 1 4 5 (by decide) r0_3 r3_6 w6.1 (G.rsymm _ _ r1_7) r1_4 w4.1 (G.rsymm _ _ r0_5))
                    · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                      · exact Or.inl (cyc7 0 3 2 7 1 4 5 (by decide) r0_3 (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ r1_7) r1_4 w4.1 (G.rsymm _ _ r0_5))
                      · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                        · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                          · exact Or.inl (cyc7 0 1 5 4 8 2 3 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r2_8) w2.1 (G.rsymm _ _ r0_3))
                          · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                            · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                              · exact Or.inl (cyc7 0 1 7 6 8 4 5 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) r6_8 (G.rsymm _ _ r4_8) w4.1 (G.rsymm _ _ r0_5))
                              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                  · exact Or.inl (cyc7 0 1 5 8 4 2 3 (by decide) w0.1 r1_5 r5_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r2_4) w2.1 (G.rsymm _ _ r0_3))
                                  · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                    · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                      · exact Or.inl (cyc7 0 3 1 7 8 4 5 (by decide) r0_3 (G.rsymm _ _ r1_3) r1_7 r7_8 (G.rsymm _ _ r4_8) w4.1 (G.rsymm _ _ r0_5))
                                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                          · exact Or.inl (cyc7 0 3 5 4 1 7 6 (by decide) r0_3 r3_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r1_4) r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                            · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                                              · exact Or.inl (cyc7 0 3 1 7 5 8 4 (by decide) r0_3 (G.rsymm _ _ r1_3) r1_7 (G.rsymm _ _ r5_7) r5_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r0_4))
                                              · exact Or.inr (cyc7 0 2 3 7 8 6 4 (by decide) b0_2 w2.2 b3_7 b7_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                                            · exact Or.inr (cyc7 0 2 3 7 5 4 6 (by decide) b0_2 w2.2 b3_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b0_6))
                                        · exact Or.inr (cyc7 2 3 5 4 6 7 8 (by decide) w2.2 b3_5 (G.bsymm _ _ w4.2) b4_6 w6.2 b7_8 (G.bsymm _ _ b2_8))
                                    · exact Or.inr (cyc7 0 1 3 7 6 4 2 (by decide) w0.2 b1_3 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b2_4) (G.bsymm _ _ b0_2))
                                · exact Or.inr (cyc7 0 1 8 6 3 7 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b3_6) b3_7 (G.bsymm _ _ b2_7) (G.bsymm _ _ b0_2))
                            · exact Or.inr (cyc7 2 3 7 6 4 5 8 (by decide) w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) w4.2 b5_8 (G.bsymm _ _ b2_8))
                        · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                          · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                            · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                              · exact Or.inl (cyc7 0 3 2 8 1 4 5 (by decide) r0_3 (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r1_8) r1_4 w4.1 (G.rsymm _ _ r0_5))
                              · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                                  · exact Or.inl (cyc7 0 3 5 6 7 1 8 (by decide) r0_3 r3_5 r5_6 w6.1 (G.rsymm _ _ r1_7) r1_8 (G.rsymm _ _ r0_8))
                                  · exact Or.inr (cyc7 2 3 7 6 5 4 8 (by decide) w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b5_6) (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b2_8))
                                · exact Or.inr (cyc7 2 6 7 3 5 4 8 (by decide) b2_6 w6.2 (G.bsymm _ _ b3_7) b3_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b2_8))
                            · exact Or.inr (cyc7 0 1 8 4 6 3 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b4_8) b4_6 (G.bsymm _ _ b3_6) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                          · exact Or.inr (cyc7 0 2 3 7 6 4 8 (by decide) b0_2 w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b0_8))
                  · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                    · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                      · exact Or.inl (cyc7 0 1 7 6 3 2 5 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r3_6) (G.rsymm _ _ w2.1) r2_5 (G.rsymm _ _ r0_5))
                      · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                            · exact Or.inl (cyc7 0 1 4 8 6 7 5 (by decide) w0.1 r1_4 r4_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ r0_5))
                            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                              · exact Or.inl (cyc7 0 1 4 8 3 2 5 (by decide) w0.1 r1_4 r4_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) r2_5 (G.rsymm _ _ r0_5))
                              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                                  · exact Or.inl (cyc7 0 1 8 4 3 2 5 (by decide) w0.1 r1_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_5 (G.rsymm _ _ r0_5))
                                  · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                      · exact Or.inl (cyc7 0 1 4 8 5 7 6 (by decide) w0.1 r1_4 r4_8 (G.rsymm _ _ r5_8) r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                          · exact Or.inl (cyc7 0 1 7 2 4 8 5 (by decide) w0.1 r1_7 (G.rsymm _ _ r2_7) r2_4 r4_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ r0_5))
                                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                            · exact Or.inl (cyc7 0 1 7 2 5 4 8 (by decide) w0.1 r1_7 (G.rsymm _ _ r2_7) r2_5 (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r0_8))
                                            · exact Or.inr (cyc7 0 2 4 3 7 6 8 (by decide) b0_2 b2_4 (G.bsymm _ _ b3_4) b3_7 (G.bsymm _ _ w6.2) b6_8 (G.bsymm _ _ b0_8))
                                        · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                            · exact Or.inl (cyc7 1 3 2 5 7 4 8 (by decide) r1_3 (G.rsymm _ _ w2.1) r2_5 r5_7 (G.rsymm _ _ r4_7) r4_8 (G.rsymm _ _ r1_8))
                                            · exact Or.inr (cyc7 0 1 3 4 6 7 2 (by decide) w0.2 b1_3 b3_4 b4_6 w6.2 (G.bsymm _ _ b2_7) (G.bsymm _ _ b0_2))
                                          · exact Or.inr (cyc7 0 2 7 4 3 8 6 (by decide) b0_2 b2_7 (G.bsymm _ _ b4_7) (G.bsymm _ _ b3_4) b3_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b0_6))
                                    · exact Or.inr (cyc7 0 2 6 4 5 8 3 (by decide) b0_2 b2_6 (G.bsymm _ _ b4_6) w4.2 b5_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ b0_3))
                                · exact Or.inr (cyc7 0 1 8 3 7 6 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b3_8) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) (G.bsymm _ _ b0_2))
                          · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                            · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                              · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                · exact Or.inl (cyc7 0 1 4 5 2 3 8 (by decide) w0.1 r1_4 w4.1 (G.rsymm _ _ r2_5) w2.1 r3_8 (G.rsymm _ _ r0_8))
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                  · rcases G.cover 0 7 (by decide) (by decide) (by decide) with r0_7|b0_7
                                    · exact Or.inl (cyc7 0 7 1 4 5 2 8 (by decide) r0_7 (G.rsymm _ _ r1_7) r1_4 w4.1 (G.rsymm _ _ r2_5) r2_8 (G.rsymm _ _ r0_8))
                                    · exact Or.inr (cyc7 0 2 3 8 4 6 7 (by decide) b0_2 w2.2 b3_8 (G.bsymm _ _ b4_8) b4_6 w6.2 (G.bsymm _ _ b0_7))
                                  · exact Or.inr (cyc7 0 2 8 4 6 7 3 (by decide) b0_2 b2_8 (G.bsymm _ _ b4_8) b4_6 w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ b0_3))
                              · exact Or.inr (cyc7 0 2 3 7 6 4 8 (by decide) b0_2 w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b0_8))
                            · exact Or.inr (cyc7 0 1 8 4 6 2 3 (by decide) w0.2 b1_8 (G.bsymm _ _ b4_8) b4_6 (G.bsymm _ _ b2_6) w2.2 (G.bsymm _ _ b0_3))
                        · exact Or.inr (cyc7 0 2 6 4 5 7 3 (by decide) b0_2 b2_6 (G.bsymm _ _ b4_6) w4.2 b5_7 (G.bsymm _ _ b3_7) (G.bsymm _ _ b0_3))
                    · exact Or.inr (cyc7 0 2 5 4 6 7 3 (by decide) b0_2 b2_5 (G.bsymm _ _ w4.2) b4_6 w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ b0_3))
              · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                    · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
                      · exact Or.inl (cyc7 0 1 4 3 2 7 6 (by decide) w0.1 r1_4 (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                      · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                        · exact Or.inl (cyc7 0 1 5 4 3 2 6 (by decide) w0.1 r1_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_6 (G.rsymm _ _ r0_6))
                        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                          · exact Or.inl (cyc7 0 1 4 5 2 3 6 (by decide) w0.1 r1_4 w4.1 (G.rsymm _ _ r2_5) w2.1 r3_6 (G.rsymm _ _ r0_6))
                          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                            · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                              · exact Or.inl (cyc7 0 4 3 2 5 7 6 (by decide) r0_4 (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_5 r5_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                              · exact Or.inr (cyc7 0 1 7 5 4 6 2 (by decide) w0.2 b1_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b2_6) (G.bsymm _ _ b0_2))
                            · exact Or.inr (cyc7 0 1 7 2 3 6 4 (by decide) w0.2 b1_7 (G.bsymm _ _ b2_7) w2.2 b3_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                    · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                      · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
                        · exact Or.inl (cyc7 0 1 4 3 6 7 5 (by decide) w0.1 r1_4 (G.rsymm _ _ r3_4) r3_6 w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ r0_5))
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                            · exact Or.inl (cyc7 0 1 4 2 6 7 5 (by decide) w0.1 r1_4 (G.rsymm _ _ r2_4) r2_6 w6.1 (G.rsymm _ _ r5_7) (G.rsymm _ _ r0_5))
                            · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                              · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                                · exact Or.inl (cyc7 0 1 4 5 2 3 8 (by decide) w0.1 r1_4 w4.1 (G.rsymm _ _ r2_5) w2.1 r3_8 (G.rsymm _ _ r0_8))
                                · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                  · exact Or.inl (cyc7 0 1 8 3 2 4 5 (by decide) w0.1 r1_8 (G.rsymm _ _ r3_8) (G.rsymm _ _ w2.1) r2_4 w4.1 (G.rsymm _ _ r0_5))
                                  · exact Or.inr (cyc7 0 2 3 6 7 1 8 (by decide) b0_2 w2.2 b3_6 w6.2 (G.bsymm _ _ b1_7) b1_8 (G.bsymm _ _ b0_8))
                              · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                                  · exact Or.inl (cyc7 0 1 8 2 3 4 5 (by decide) w0.1 r1_8 (G.rsymm _ _ r2_8) w2.1 r3_4 w4.1 (G.rsymm _ _ r0_5))
                                  · exact Or.inr (cyc7 0 1 7 3 8 2 6 (by decide) w0.2 b1_7 (G.bsymm _ _ b3_7) b3_8 (G.bsymm _ _ b2_8) b2_6 (G.bsymm _ _ b0_6))
                                · exact Or.inr (cyc7 0 1 8 3 7 6 2 (by decide) w0.2 b1_8 (G.bsymm _ _ b3_8) b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b2_6) (G.bsymm _ _ b0_2))
                          · exact Or.inr (cyc7 0 1 7 3 2 4 6 (by decide) w0.2 b1_7 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) b2_4 b4_6 (G.bsymm _ _ b0_6))
                      · exact Or.inr (cyc7 0 2 3 7 5 4 6 (by decide) b0_2 w2.2 b3_7 (G.bsymm _ _ b5_7) (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b0_6))
                  · exact Or.inr (cyc7 0 1 7 6 4 3 2 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                · exact Or.inr (cyc7 0 1 7 6 4 5 2 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
            · exact Or.inr (cyc7 0 1 4 6 7 3 2 (by decide) w0.2 b1_4 b4_6 w6.2 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
          · exact Or.inr (cyc7 0 2 3 7 6 4 5 (by decide) b0_2 w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b0_5))
      · rcases G.cover 2 7 (by decide) (by decide) (by decide) with r2_7|b2_7
        · rcases G.cover 3 6 (by decide) (by decide) (by decide) with r3_6|b3_6
          · rcases G.cover 3 7 (by decide) (by decide) (by decide) with r3_7|b3_7
            · rcases G.cover 1 7 (by decide) (by decide) (by decide) with r1_7|b1_7
              · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                  · exact Or.inl (cyc7 0 1 7 2 3 5 4 (by decide) w0.1 r1_7 (G.rsymm _ _ r2_7) w2.1 r3_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                    · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                      · exact Or.inl (cyc7 0 1 6 3 2 5 4 (by decide) w0.1 r1_6 (G.rsymm _ _ r3_6) (G.rsymm _ _ w2.1) r2_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                      · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                        · exact Or.inl (cyc7 0 1 6 3 7 2 4 (by decide) w0.1 r1_6 (G.rsymm _ _ r3_6) r3_7 (G.rsymm _ _ r2_7) r2_4 (G.rsymm _ _ r0_4))
                        · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                          · exact Or.inl (cyc7 0 1 6 3 7 5 4 (by decide) w0.1 r1_6 (G.rsymm _ _ r3_6) r3_7 (G.rsymm _ _ r5_7) (G.rsymm _ _ w4.1) (G.rsymm _ _ r0_4))
                          · exact Or.inr (cyc7 0 1 5 7 6 4 2 (by decide) w0.2 b1_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b2_4) (G.bsymm _ _ b0_2))
                    · exact Or.inr (cyc7 0 1 6 4 5 3 2 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b3_5) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                · rcases G.cover 5 6 (by decide) (by decide) (by decide) with r5_6|b5_6
                  · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                    · exact Or.inl (cyc7 0 1 7 2 3 6 5 (by decide) w0.1 r1_7 (G.rsymm _ _ r2_7) w2.1 r3_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ r0_5))
                    · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                      · exact Or.inl (cyc7 1 4 5 6 3 2 7 (by decide) r1_4 w4.1 r5_6 (G.rsymm _ _ r3_6) (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ r1_7))
                      · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                        · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                          · exact Or.inl (cyc7 2 3 7 6 5 4 8 (by decide) w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r5_6) (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r2_8))
                          · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                            · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                              · exact Or.inl (cyc7 0 1 7 6 3 2 8 (by decide) w0.1 r1_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r3_6) (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r0_8))
                              · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                  · exact Or.inl (cyc7 2 3 8 7 6 5 4 (by decide) w2.1 r3_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r5_6) (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4))
                                  · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                    · rcases G.cover 1 8 (by decide) (by decide) (by decide) with r1_8|b1_8
                                      · exact Or.inl (cyc7 1 7 5 6 3 2 8 (by decide) r1_7 (G.rsymm _ _ r5_7) r5_6 (G.rsymm _ _ r3_6) (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r1_8))
                                      · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                        · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                          · exact Or.inl (cyc7 0 1 7 2 3 5 6 (by decide) w0.1 r1_7 (G.rsymm _ _ r2_7) w2.1 r3_5 r5_6 (G.rsymm _ _ r0_6))
                                          · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                                            · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                                              · exact Or.inl (cyc7 1 3 5 6 2 8 7 (by decide) r1_3 r3_5 r5_6 (G.rsymm _ _ r2_6) r2_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r1_7))
                                              · exact Or.inr (cyc7 0 2 6 4 5 1 8 (by decide) b0_2 b2_6 (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b1_5) b1_8 (G.bsymm _ _ b0_8))
                                            · exact Or.inr (cyc7 0 2 3 1 5 4 6 (by decide) b0_2 w2.2 (G.bsymm _ _ b1_3) b1_5 (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b0_6))
                                        · exact Or.inr (cyc7 0 1 5 3 2 4 8 (by decide) w0.2 b1_5 (G.bsymm _ _ b3_5) (G.bsymm _ _ w2.2) b2_4 b4_8 (G.bsymm _ _ b0_8))
                                    · exact Or.inr (cyc7 0 1 5 7 6 4 2 (by decide) w0.2 b1_5 b5_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b2_4) (G.bsymm _ _ b0_2))
                                · exact Or.inr (cyc7 0 1 5 4 6 7 8 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                            · exact Or.inr (cyc7 0 1 5 4 8 3 2 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b3_8) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
                        · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                              · exact Or.inl (cyc7 2 3 6 5 4 8 7 (by decide) w2.1 r3_6 (G.rsymm _ _ r5_6) (G.rsymm _ _ w4.1) r4_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r2_7))
                              · rcases G.cover 3 5 (by decide) (by decide) (by decide) with r3_5|b3_5
                                · rcases G.cover 0 3 (by decide) (by decide) (by decide) with r0_3|b0_3
                                  · exact Or.inl (cyc7 0 1 7 8 6 5 3 (by decide) w0.1 r1_7 r7_8 (G.rsymm _ _ r6_8) (G.rsymm _ _ r5_6) (G.rsymm _ _ r3_5) (G.rsymm _ _ r0_3))
                                  · exact Or.inr (cyc7 0 1 5 4 8 2 3 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_8 (G.bsymm _ _ b2_8) w2.2 (G.bsymm _ _ b0_3))
                                · exact Or.inr (cyc7 0 1 4 8 2 3 5 (by decide) w0.2 b1_4 b4_8 (G.bsymm _ _ b2_8) w2.2 b3_5 (G.bsymm _ _ b0_5))
                            · exact Or.inr (cyc7 0 1 4 6 7 8 2 (by decide) w0.2 b1_4 b4_6 w6.2 b7_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                          · exact Or.inr (cyc7 0 1 5 4 6 8 2 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_6 b6_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                  · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                    · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                      · exact Or.inl (cyc7 0 1 7 2 3 4 5 (by decide) w0.1 r1_7 (G.rsymm _ _ r2_7) w2.1 r3_4 w4.1 (G.rsymm _ _ r0_5))
                      · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                        · rcases G.cover 2 8 (by decide) (by decide) (by decide) with r2_8|b2_8
                          · rcases G.cover 0 8 (by decide) (by decide) (by decide) with r0_8|b0_8
                            · exact Or.inl (cyc7 0 1 3 6 7 2 8 (by decide) w0.1 r1_3 r3_6 w6.1 (G.rsymm _ _ r2_7) r2_8 (G.rsymm _ _ r0_8))
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                              · exact Or.inl (cyc7 1 3 4 5 8 2 7 (by decide) r1_3 r3_4 w4.1 r5_8 (G.rsymm _ _ r2_8) r2_7 (G.rsymm _ _ r1_7))
                              · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                                  · exact Or.inl (cyc7 1 3 4 5 2 8 7 (by decide) r1_3 r3_4 w4.1 (G.rsymm _ _ r2_5) r2_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ r1_7))
                                  · rcases G.cover 3 8 (by decide) (by decide) (by decide) with r3_8|b3_8
                                    · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                                      · exact Or.inl (cyc7 0 1 3 2 8 7 6 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r7_8) (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                                      · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                                          · exact Or.inl (cyc7 1 3 6 7 8 2 4 (by decide) r1_3 r3_6 w6.1 r7_8 (G.rsymm _ _ r2_8) r2_4 (G.rsymm _ _ r1_4))
                                          · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                            · exact Or.inl (cyc7 1 4 3 2 8 6 7 (by decide) r1_4 (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r1_7))
                                            · exact Or.inr (cyc7 0 1 5 2 4 6 8 (by decide) w0.2 b1_5 (G.bsymm _ _ b2_5) b2_4 b4_6 b6_8 (G.bsymm _ _ b0_8))
                                        · rcases G.cover 1 2 (by decide) (by decide) (by decide) with r1_2|b1_2
                                          · rcases G.cover 5 7 (by decide) (by decide) (by decide) with r5_7|b5_7
                                            · exact Or.inl (cyc7 1 2 8 3 4 5 7 (by decide) r1_2 r2_8 (G.rsymm _ _ r3_8) r3_4 w4.1 r5_7 (G.rsymm _ _ r1_7))
                                            · exact Or.inr (cyc7 0 1 4 6 7 5 2 (by decide) w0.2 b1_4 b4_6 w6.2 (G.bsymm _ _ b5_7) (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
                                          · exact Or.inr (cyc7 0 2 1 4 6 5 8 (by decide) b0_2 (G.bsymm _ _ b1_2) b1_4 b4_6 (G.bsymm _ _ b5_6) b5_8 (G.bsymm _ _ b0_8))
                                    · exact Or.inr (cyc7 0 2 3 8 5 6 4 (by decide) b0_2 w2.2 b3_8 (G.bsymm _ _ b5_8) b5_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                                · exact Or.inr (cyc7 0 1 5 4 6 7 8 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_6 w6.2 b7_8 (G.bsymm _ _ b0_8))
                          · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                            · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                              · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                                · exact Or.inl (cyc7 1 3 4 5 8 6 7 (by decide) r1_3 r3_4 w4.1 r5_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r1_7))
                                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                  · rcases G.cover 1 6 (by decide) (by decide) (by decide) with r1_6|b1_6
                                    · exact Or.inl (cyc7 1 6 8 4 3 2 7 (by decide) r1_6 r6_8 (G.rsymm _ _ r4_8) (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ r1_7))
                                    · exact Or.inr (cyc7 0 1 6 4 5 8 2 (by decide) w0.2 b1_6 (G.bsymm _ _ b4_6) w4.2 b5_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                                  · exact Or.inr (cyc7 0 1 5 6 4 8 2 (by decide) w0.2 b1_5 b5_6 (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                              · exact Or.inr (cyc7 0 1 5 4 6 8 2 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_6 b6_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                            · exact Or.inr (cyc7 0 1 5 6 7 8 2 (by decide) w0.2 b1_5 b5_6 w6.2 b7_8 (G.bsymm _ _ b2_8) (G.bsymm _ _ b0_2))
                        · exact Or.inr (cyc7 0 2 3 1 5 6 4 (by decide) b0_2 w2.2 (G.bsymm _ _ b1_3) b1_5 b5_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                    · exact Or.inr (cyc7 0 1 5 6 4 3 2 (by decide) w0.2 b1_5 b5_6 (G.bsymm _ _ b4_6) (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
              · rcases G.cover 3 4 (by decide) (by decide) (by decide) with r3_4|b3_4
                · rcases G.cover 2 5 (by decide) (by decide) (by decide) with r2_5|b2_5
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                    · rcases G.cover 1 4 (by decide) (by decide) (by decide) with r1_4|b1_4
                      · exact Or.inl (cyc7 0 1 4 3 2 7 6 (by decide) w0.1 r1_4 (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                      · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                        · exact Or.inl (cyc7 0 4 5 2 3 7 6 (by decide) r0_4 w4.1 (G.rsymm _ _ r2_5) w2.1 r3_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                        · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                          · exact Or.inl (cyc7 0 5 4 3 2 7 6 (by decide) r0_5 (G.rsymm _ _ w4.1) (G.rsymm _ _ r3_4) (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ w6.1) (G.rsymm _ _ r0_6))
                          · rcases G.cover 2 6 (by decide) (by decide) (by decide) with r2_6|b2_6
                            · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                              · exact Or.inl (cyc7 0 1 3 4 5 2 6 (by decide) w0.1 r1_3 r3_4 w4.1 (G.rsymm _ _ r2_5) r2_6 (G.rsymm _ _ r0_6))
                              · exact Or.inr (cyc7 0 2 3 1 7 6 4 (by decide) b0_2 w2.2 (G.bsymm _ _ b1_3) b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                            · exact Or.inr (cyc7 0 2 6 7 1 4 5 (by decide) b0_2 b2_6 w6.2 (G.bsymm _ _ b1_7) b1_4 w4.2 (G.bsymm _ _ b0_5))
                    · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                      · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
                        · exact Or.inl (cyc7 0 1 3 6 7 2 5 (by decide) w0.1 r1_3 r3_6 w6.1 (G.rsymm _ _ r2_7) r2_5 (G.rsymm _ _ r0_5))
                        · rcases G.cover 2 4 (by decide) (by decide) (by decide) with r2_4|b2_4
                          · rcases G.cover 0 4 (by decide) (by decide) (by decide) with r0_4|b0_4
                            · exact Or.inl (cyc7 0 1 3 6 7 2 4 (by decide) w0.1 r1_3 r3_6 w6.1 (G.rsymm _ _ r2_7) r2_4 (G.rsymm _ _ r0_4))
                            · rcases G.cover 5 8 (by decide) (by decide) (by decide) with r5_8|b5_8
                              · rcases G.cover 6 8 (by decide) (by decide) (by decide) with r6_8|b6_8
                                · exact Or.inl (cyc7 2 3 4 5 8 6 7 (by decide) w2.1 r3_4 w4.1 r5_8 (G.rsymm _ _ r6_8) w6.1 (G.rsymm _ _ r2_7))
                                · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                  · exact Or.inl (cyc7 2 3 6 7 8 5 4 (by decide) w2.1 r3_6 w6.1 r7_8 (G.rsymm _ _ r5_8) (G.rsymm _ _ w4.1) (G.rsymm _ _ r2_4))
                                  · exact Or.inr (cyc7 0 1 7 8 6 4 5 (by decide) w0.2 b1_7 b7_8 (G.bsymm _ _ b6_8) (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b0_5))
                              · rcases G.cover 7 8 (by decide) (by decide) (by decide) with r7_8|b7_8
                                · rcases G.cover 4 8 (by decide) (by decide) (by decide) with r4_8|b4_8
                                  · exact Or.inl (cyc7 2 3 6 7 8 4 5 (by decide) w2.1 r3_6 w6.1 r7_8 (G.rsymm _ _ r4_8) w4.1 (G.rsymm _ _ r2_5))
                                  · exact Or.inr (cyc7 0 1 7 6 4 8 5 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) b4_8 (G.bsymm _ _ b5_8) (G.bsymm _ _ b0_5))
                                · exact Or.inr (cyc7 0 1 5 8 7 6 4 (by decide) w0.2 b1_5 b5_8 (G.bsymm _ _ b7_8) (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b0_4))
                          · exact Or.inr (cyc7 0 2 4 5 1 7 6 (by decide) b0_2 b2_4 w4.2 (G.bsymm _ _ b1_5) b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b0_6))
                      · exact Or.inr (cyc7 0 2 3 1 5 4 6 (by decide) b0_2 w2.2 (G.bsymm _ _ b1_3) b1_5 (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b0_6))
                  · exact Or.inr (cyc7 0 1 7 6 4 5 2 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b2_5) (G.bsymm _ _ b0_2))
                · exact Or.inr (cyc7 0 1 7 6 4 3 2 (by decide) w0.2 b1_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) (G.bsymm _ _ b3_4) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
            · rcases G.cover 0 5 (by decide) (by decide) (by decide) with r0_5|b0_5
              · rcases G.cover 4 7 (by decide) (by decide) (by decide) with r4_7|b4_7
                · rcases G.cover 1 3 (by decide) (by decide) (by decide) with r1_3|b1_3
                  · exact Or.inl (cyc7 0 1 3 2 7 4 5 (by decide) w0.1 r1_3 (G.rsymm _ _ w2.1) r2_7 (G.rsymm _ _ r4_7) w4.1 (G.rsymm _ _ r0_5))
                  · rcases G.cover 0 6 (by decide) (by decide) (by decide) with r0_6|b0_6
                    · exact Or.inl (cyc7 0 5 4 7 2 3 6 (by decide) r0_5 (G.rsymm _ _ w4.1) r4_7 (G.rsymm _ _ r2_7) w2.1 r3_6 (G.rsymm _ _ r0_6))
                    · exact Or.inr (cyc7 0 2 3 1 5 4 6 (by decide) b0_2 w2.2 (G.bsymm _ _ b1_3) b1_5 (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b0_6))
                · exact Or.inr (cyc7 0 1 5 4 7 3 2 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_7 (G.bsymm _ _ b3_7) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
              · exact Or.inr (cyc7 0 2 3 7 6 4 5 (by decide) b0_2 w2.2 b3_7 (G.bsymm _ _ w6.2) (G.bsymm _ _ b4_6) w4.2 (G.bsymm _ _ b0_5))
          · exact Or.inr (cyc7 0 1 5 4 6 3 2 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_6 (G.bsymm _ _ b3_6) (G.bsymm _ _ w2.2) (G.bsymm _ _ b0_2))
        · exact Or.inr (cyc7 0 1 5 4 6 7 2 (by decide) w0.2 b1_5 (G.bsymm _ _ w4.2) b4_6 w6.2 (G.bsymm _ _ b2_7) (G.bsymm _ _ b0_2))

end WildCycles
