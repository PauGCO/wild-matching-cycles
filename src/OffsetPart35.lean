import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_727 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b3_11 : G.blue 3 11) (r7_10 : G.red 7 10) (r9_11 : G.red 9 11) (r1_2 : G.red 1 2) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · exact Or.inl (fast9 8068247077665 0 1 2 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
  · rcases e6 G with r0_8|b0_8
    · exact Or.inl (fast9 130332124791585 0 1 2 3 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
    · rcases e40 G with r4_10|b4_10
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 113251049816865 0 1 2 3 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 78435508035840 2 3 7 11 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
          · rcases e50 G with r6_10|b6_10
            · rcases e53 G with r7_9|b7_9
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 9239817437985 0 1 2 3 7 9 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_0 G r0_4))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167569491247905 0 1 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151141241340705 0 1 2 3 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 132376261374480 1 2 3 7 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_1 G r1_4))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 6895847289360 1 2 3 9 8 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_1 G r1_7))
                            · exact Or.inr (fast10 169326206486305 0 1 4 6 7 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169325669746465 0 1 7 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 115965459186465 0 1 2 3 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                      · exact Or.inr (fast10 169334259681025 0 8 7 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e57 G with r8_11|b8_11
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 115965459186465 0 1 2 3 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 96982090195200 2 3 9 8 11 7 6 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_2 G r2_4))
                    · exact Or.inr (fast10 169540697097985 0 8 9 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 106135523709985 0 1 5 2 3 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
            · rcases e45 G with r5_9|b5_9
              · rcases e52 G with r7_8|b7_8
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 508157313825 0 1 2 3 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 148711369224720 1 2 3 9 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                    · exact Or.inr (fast10 111051556943905 0 1 7 6 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 113295200637985 0 1 5 2 3 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_0 G b0_8))
              · exact Or.inr (fast10 76527836803585 0 2 3 11 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
      · rcases e43 G with r5_7|b5_7
        · rcases e25 G with r2_9|b2_9
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 105898601693985 0 1 2 3 9 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 6895310549520 1 2 3 9 8 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_1 G r1_4))
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 8068105519905 0 1 2 3 9 8 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_0 G r0_5))
                · rcases e49 G with r6_9|b6_9
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 10412443583265 0 1 2 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 165507906945825 0 1 2 3 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 111275900739840 2 3 9 8 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e45 G with r5_9|b5_9
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 132218694808080 1 2 3 9 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7))
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 9240896090640 1 2 3 4 5 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_1 G r1_7))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 149079124680960 2 3 7 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                    · rcases e53 G with r7_9|b7_9
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 113612622435105 0 1 2 8 9 11 10 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_0 G r0_3))
                                        · rcases e7 G with r0_9|b0_9
                                          · exact Or.inl (fast9 113903874884385 0 1 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                          · rcases e16 G with r1_8|b1_8
                                            · exact Or.inl (fast9 132393524539920 1 2 3 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                                            · exact Or.inr (fast10 76592159535745 0 2 3 11 10 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 76529992610305 0 2 3 11 10 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 148797363597840 1 2 3 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                                  · exact Or.inr (fast10 186113821533985 0 1 5 9 8 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 76527836803585 0 2 3 11 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 75868893753985 0 2 3 11 10 4 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5) b1_7 (b7_6 G) (b6_0 G b0_6))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 149079472484880 1 2 3 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                          · exact Or.inr (fast10 132164744733985 0 1 9 8 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 169350647809825 0 1 5 4 6 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e32 G with r3_8|b3_8
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 94848068624640 2 3 8 9 11 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) (r6_2 G r2_6))
                        · exact Or.inr (fast10 76527868260865 0 2 3 11 10 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 111703680643105 0 1 5 4 10 11 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                    · exact Or.inr (fast10 93020536137505 0 1 4 10 11 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 111712102807585 0 1 5 4 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 148435230956065 0 1 5 7 6 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))

theorem b910_728 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (_b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b3_11 : G.blue 3 11) (r7_10 : G.red 7 10) (r9_11 : G.red 9 11) (b1_2 : G.blue 1 2) (r5_10 : G.red 5 10) (b2_4 : G.blue 2 4) (r0_7 : G.red 0 7) (b1_4 : G.blue 1 4) (r0_4 : G.red 0 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · exact Or.inl (fast9 7985963814945 0 1 8 9 3 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 r7_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
  · rcases e21 G with r2_5|b2_5
    · exact Or.inl (fast9 9240893871105 0 4 5 2 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
    · rcases e50 G with r6_10|b6_10
      · rcases e17 G with r1_9|b1_9
        · exact Or.inl (fast9 7904191660065 0 1 9 3 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
        · rcases e52 G with r7_8|b7_8
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 7994553741345 0 1 3 9 8 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 4988154834945 0 4 5 10 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 127979693932545 0 4 5 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                · rcases e45 G with r5_9|b5_9
                  · rcases e58 G with r9_10|b9_10
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 8110031327265 0 1 6 7 3 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 r9_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 59855830843425 0 1 11 7 6 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 8066762883105 0 1 7 3 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 113613028327425 0 4 5 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 88004762298145 0 1 7 6 11 3 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 663695537185 0 1 3 2 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 132602925482785 0 1 2 5 4 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 88622464713505 0 1 2 3 11 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 78437246173185 0 4 5 11 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
            · exact Or.inr (fast10 140751538657825 0 1 8 7 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · rcases e49 G with r6_9|b6_9
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 111551444025345 0 4 5 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
          · exact Or.inr (fast10 148447059876385 0 1 8 5 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 113911260140560 1 4 5 2 3 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_1 G b1_8))

theorem b910_729 (_b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b3_11 : G.blue 3 11) (r7_10 : G.red 7 10) (r9_11 : G.red 9 11) (b1_2 : G.blue 1 2) (r5_10 : G.red 5 10) (_b2_4 : G.blue 2 4) (r0_7 : G.red 0 7) (b1_4 : G.blue 1 4) (b0_4 : G.blue 0 4) (r6_10 : G.red 6 10) (r1_8 : G.red 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e3 G with r0_5|b0_5
  · exact Or.inl (fast9 9085593341985 0 1 8 9 3 7 6 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_0 G r0_5))
  · rcases e21 G with r2_5|b2_5
    · exact Or.inl (fast9 9086279112225 0 1 8 9 3 2 5 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 r5_10 (r10_7 G r7_10) (r7_0 G r0_7))
    · rcases e22 G with r2_6|b2_6
      · exact Or.inl (fast9 9086389212705 0 1 8 9 3 2 6 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 r6_10 (r10_7 G r7_10) (r7_0 G r0_7))
      · rcases e8 G with r0_10|b0_10
        · rcases e27 G with r2_11|b2_11
          · exact Or.inl (fast9 133330817275425 0 1 8 9 3 2 11 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_7 G r7_11) r7_10 (r10_0 G r0_10))
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 9086279503905 0 1 8 9 3 4 5 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_0 G r0_7))
            · rcases e58 G with r9_10|b9_10
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 8124333315105 0 1 8 2 3 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                · rcases e43 G with r5_7|b5_7
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 10185387343905 0 1 8 9 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 150922583887905 0 1 8 9 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 7986768533025 0 1 8 9 3 2 10 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_5 G r5_10) r5_7 (r7_0 G r0_7))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e53 G with r7_9|b7_9
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 151128423555105 0 1 8 6 7 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 88540862563105 0 1 2 3 11 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_6 G b6_11) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 88512676840225 0 1 2 3 11 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 88615745635105 0 1 2 3 11 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 150922583887905 0 1 8 9 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 7986894362145 0 1 8 9 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 129744932914465 0 1 4 3 2 10 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
              · rcases e38 G with r4_8|b4_8
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 151128423555105 0 1 8 6 7 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 95073547731745 0 1 2 3 11 10 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_0 G b0_4))
                · exact Or.inr (fast10 95073407157025 0 1 2 3 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
        · rcases e38 G with r4_8|b4_8
          · rcases e43 G with r5_7|b5_7
            · rcases e15 G with r1_7|b1_7
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 132231574083105 0 1 8 9 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 4978678075425 0 1 7 10 5 4 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 7922476449825 0 1 9 8 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 132369013036065 0 1 8 2 3 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                      · exact Or.inr (fast10 169694161176385 0 4 5 1 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169325669746465 0 1 7 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169326237943585 0 1 4 5 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 92786594445345 0 1 8 10 11 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_0 G r0_7))
            · exact Or.inr (fast10 169326488618785 0 1 5 4 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_730 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b3_11 : G.blue 3 11) (r7_10 : G.red 7 10) (r9_11 : G.red 9 11) (b1_2 : G.blue 1 2) (r5_10 : G.red 5 10) (b2_4 : G.blue 2 4) (r0_7 : G.red 0 7) (_b1_4 : G.blue 1 4) (b0_4 : G.blue 0 4) (r6_10 : G.red 6 10) (b1_8 : G.blue 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e21 G with r2_5|b2_5
  · rcases e17 G with r1_9|b1_9
    · exact Or.inl (fast9 7905296270625 0 1 9 3 2 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
    · rcases e52 G with r7_8|b7_8
      · rcases e40 G with r4_10|b4_10
        · exact Or.inl (fast9 113611290190080 2 3 7 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 132376068890880 2 3 7 6 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
          · exact Or.inr (fast10 148657492367905 0 1 9 8 6 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · rcases e40 G with r4_10|b4_10
        · exact Or.inl (fast9 78435508035840 2 3 7 11 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
        · exact Or.inr (fast10 148448112712225 0 1 8 7 6 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · rcases e58 G with r9_10|b9_10
    · rcases e51 G with r6_11|b6_11
      · rcases e28 G with r3_4|b3_4
        · exact Or.inl (fast9 127979693936640 3 4 5 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7))
        · rcases e8 G with r0_10|b0_10
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 115965274632225 0 1 3 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 80634312065025 0 7 6 11 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
              · rcases e18 G with r1_10|b1_10
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 144399216437025 0 1 10 8 9 3 2 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 3661862299425 0 1 10 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e40 G with r4_10|b4_10
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 127979692949505 0 5 4 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 144480826294305 0 1 10 4 5 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 144480820810785 0 1 10 2 3 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                · exact Or.inr (fast10 150920861481505 0 1 8 9 5 4 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                              · exact Or.inr (fast10 590113027105 0 1 3 2 6 7 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 126815758712865 0 1 10 5 9 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 148730426071585 0 1 5 9 8 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 126858704213025 0 1 10 2 3 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 144656231104545 0 1 10 5 4 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 132149006057505 0 1 9 3 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 88186819340065 0 1 9 8 11 3 2 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 75868578330145 0 1 3 11 10 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 88470287172385 0 1 2 3 11 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                            · exact Or.inr (fast10 149159924741665 0 1 3 4 5 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 88470035514145 0 1 2 3 11 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                · rcases e23 G with r2_7|b2_7
                  · rcases e7 G with r0_9|b0_9
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 10412124824865 0 1 6 7 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 63223327913505 0 1 11 6 7 2 3 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 r9_10 (r10_0 G r0_10))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 128196776689665 0 7 6 10 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 151076313519105 0 6 7 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e53 G with r7_9|b7_9
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 80416376029185 0 9 8 11 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 73669870638625 0 1 10 11 3 2 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 88543334908705 0 1 2 3 11 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e45 G with r5_9|b5_9
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 150977234027265 0 7 2 3 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e37 G with r4_7|b4_7
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 63223327913505 0 1 11 6 7 2 3 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 r9_10 (r10_0 G r0_10))
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 113903153460225 0 7 3 2 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 94766649319680 2 3 9 6 11 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_2 G r2_7))
                                      · exact Or.inr (fast10 141179957320225 0 1 5 4 6 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 151003114521345 0 7 2 3 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 140768999414305 0 1 5 4 7 6 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 88470287172385 0 1 2 3 11 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                            · exact Or.inr (fast10 141179925862945 0 1 6 4 5 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 88470035514145 0 1 2 3 11 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                    · exact Or.inr (fast10 74393136420385 0 1 10 11 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e42 G with r5_6|b5_6
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 132392958623745 0 7 6 5 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · exact Or.inr (fast10 169541233837840 1 8 9 4 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 73669302441505 0 1 10 11 3 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 73712242611745 0 1 10 11 3 2 7 6 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_0 G b0_8))
          · rcases e25 G with r2_9|b2_9
            · rcases e45 G with r5_9|b5_9
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 8042735219745 0 1 3 2 9 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 6151272341760 2 3 7 6 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 146854400958720 2 3 7 6 10 5 4 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_9 G r9_11) (r9_2 G r2_9))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 4834304493345 0 1 6 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 95211714781440 2 3 7 6 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_2 G r2_9))
                          · rcases e17 G with r1_9|b1_9
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 148642744780065 0 1 9 3 2 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                              · exact Or.inr (fast10 169337780799265 0 1 8 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169548135630625 0 1 9 8 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169326488618785 0 1 5 4 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169612559157025 0 1 8 9 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169612560270625 0 1 8 9 2 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e53 G with r7_9|b7_9
        · rcases e45 G with r5_9|b5_9
          · rcases e24 G with r2_8|b2_8
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 9180077564160 2 3 4 5 9 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 5949409992960 2 3 7 6 10 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_8 (r8_2 G r2_8))
                · rcases e8 G with r0_10|b0_10
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 9232307991585 0 1 3 2 8 9 5 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_7 G r7_10) (r7_0 G r0_7))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 63253057132065 0 1 11 7 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 7931059782945 0 1 9 3 2 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 132393177719040 2 3 7 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                            · exact Or.inr (fast10 140962555075105 0 1 9 8 4 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 141171400940065 0 1 5 4 8 9 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 132393177719040 2 3 7 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                    · exact Or.inr (fast10 169326807503905 0 1 5 2 3 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e17 G with r1_9|b1_9
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 7905296597025 0 1 9 3 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 7931064287265 0 1 9 5 4 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e8 G with r0_10|b0_10
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 115656892630305 0 1 9 3 2 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 150841231164705 0 1 9 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 5722886111265 0 1 9 8 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 6805651997985 0 1 9 3 2 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_0 G r0_7))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 10103382561825 0 1 9 2 3 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 123433210438945 0 1 8 9 2 3 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e49 G with r6_9|b6_9
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 10412081098785 0 1 3 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                  · rcases e43 G with r5_7|b5_7
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 150840600379425 0 1 9 3 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e7 G with r0_9|b0_9
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 63188639219745 0 1 11 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                          · rcases e14 G with r1_6|b1_6
                                            · exact Or.inl (fast9 10412131418145 0 1 6 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 10103382561825 0 1 9 2 3 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                                              · rcases e44 G with r5_8|b5_8
                                                · exact Or.inl (fast9 10137539837985 0 1 9 6 7 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                                                · exact Or.inr (fast10 70884200699425 0 1 6 11 3 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 106279053064225 0 1 5 4 6 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 105568276206625 0 1 8 2 3 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 141171400940065 0 1 5 4 8 9 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 140760694692385 0 1 5 4 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e23 G with r2_7|b2_7
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 8042735219745 0 1 3 2 9 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 6822915735585 0 1 9 8 6 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_0 G r0_7))
                              · exact Or.inr (fast10 169354995315745 0 1 3 2 5 4 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_6 G b6_8) b6_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169326807373345 0 1 5 4 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169758585816865 0 1 5 4 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e25 G with r2_9|b2_9
                      · rcases e8 G with r0_10|b0_10
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 115656897134625 0 1 9 5 4 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 8042735219745 0 1 3 2 9 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 9003988964385 0 1 9 2 3 7 6 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_0 G r0_5))
                              · exact Or.inr (fast10 105568277189665 0 1 8 2 3 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 169326807503905 0 1 5 2 3 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 123435615937825 0 1 8 9 2 3 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
              · rcases e37 G with r4_7|b4_7
                · rcases e8 G with r0_10|b0_10
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 10412081098785 0 1 3 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 150977231677185 0 7 4 5 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 9239436468480 2 3 7 4 5 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_2 G r2_6))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 63188639219745 0 1 11 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 10412131418145 0 1 6 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 10329937639425 0 7 4 5 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_0 G r0_10))
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 149062581227520 3 8 5 4 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9))
                                      · exact Or.inr (fast10 148657559721505 0 1 9 8 3 2 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 140960949770785 0 1 9 8 5 4 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 105776548575265 0 1 9 8 6 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 105567168919585 0 1 8 7 6 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 169548269946145 0 1 9 8 2 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 123371191428385 0 1 9 8 2 3 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
          · exact Or.inr (fast10 141025374280225 0 1 8 9 5 4 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 123434508650785 0 1 8 9 7 6 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
    · exact Or.inr (fast10 111338447337505 0 1 8 9 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))

theorem b910_731 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b3_11 : G.blue 3 11) (r7_10 : G.red 7 10) (r9_11 : G.red 9 11) (b1_2 : G.blue 1 2) (r5_10 : G.red 5 10) (b2_4 : G.blue 2 4) (b0_7 : G.blue 0 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · rcases e38 G with r4_8|b4_8
    · rcases e50 G with r6_10|b6_10
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 92802173640960 2 3 7 10 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
        · rcases e18 G with r1_10|b1_10
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 3742000238625 0 1 10 7 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 3815340859425 0 1 10 6 7 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
              · rcases e57 G with r8_11|b8_11
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 151076598730785 0 1 6 7 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 10258395389985 0 1 4 8 9 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 3326607716385 0 1 10 5 4 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 149078906572800 3 7 6 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 129757560971520 2 3 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 164407925940480 2 3 7 6 10 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_4 G r4_10) r4_8 (r8_9 G) r9_11 (r11_2 G r2_11))
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 128196777676800 3 7 6 10 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9))
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 6151272341760 2 3 7 6 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 149070318735360 3 7 6 8 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9))
                                        · exact Or.inr (fast10 88479166039585 0 1 4 5 11 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 94560844202785 0 1 2 3 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 149070318735360 3 7 6 8 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9))
                              · exact Or.inr (fast10 95073547731745 0 1 2 3 11 10 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_0 G b0_4))
                      · rcases e17 G with r1_9|b1_9
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 93003817881600 3 7 6 10 11 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_3 G r3_9))
                          · exact Or.inr (fast10 436634927905 0 1 2 3 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 226181535265 0 1 9 8 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e49 G with r6_9|b6_9
                  · rcases e53 G with r7_9|b7_9
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 10258395389985 0 1 4 8 9 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 149070318735360 3 7 6 8 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9))
                        · exact Or.inr (fast10 123182501815585 0 1 4 5 2 3 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 88470035514145 0 1 2 3 11 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                  · exact Or.inr (fast10 88467881673505 0 1 2 3 11 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 73670122296865 0 1 10 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 131944234116385 0 1 5 4 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
    · rcases e49 G with r6_9|b6_9
      · rcases e16 G with r1_8|b1_8
        · rcases e2 G with r0_4|b0_4
          · exact Or.inl (fast9 7985963814945 0 1 8 9 3 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 r7_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
          · rcases e50 G with r6_10|b6_10
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 4988154834960 1 4 5 10 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_1 G r1_8))
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 9085593341985 0 1 8 9 3 7 6 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_0 G r0_5))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 150922583887905 0 1 8 9 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 10185380750625 0 1 8 9 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 141101101184545 0 1 4 8 9 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 131944234116385 0 1 5 4 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
        · rcases e51 G with r6_11|b6_11
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 97200286736640 2 3 7 6 11 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_5 G r5_10) (r5_2 G r2_5))
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 115965274632225 0 1 3 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e58 G with r9_10|b9_10
                · rcases e45 G with r5_9|b5_9
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 150978573852705 0 1 4 5 9 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e57 G with r8_11|b8_11
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 130041278238720 3 4 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 10309053468705 0 1 6 7 3 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 109333854093345 0 1 10 7 6 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 3936203334945 0 1 10 8 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                    · rcases e50 G with r6_10|b6_10
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 144655907841825 0 1 10 6 7 3 2 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 3919028969505 0 1 10 4 5 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                          · rcases e25 G with r2_9|b2_9
                                            · exact Or.inl (fast9 74287448881185 0 1 10 11 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                                            · exact Or.inr (fast10 445220668705 0 1 5 3 2 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 131944235229985 0 1 2 5 4 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 726444561985 0 7 6 1 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 73670122296865 0 1 10 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 70384472315425 0 1 8 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 113252536701985 0 1 5 2 3 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 445222761505 0 1 3 2 5 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 76308693924385 0 1 3 11 10 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
          · rcases e44 G with r5_8|b5_8
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 113628536643840 2 3 7 6 9 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_2 G r2_5))
              · exact Or.inr (fast10 140753214141985 0 1 8 4 5 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 140753213158945 0 1 8 5 4 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
      · rcases e41 G with r4_11|b4_11
        · rcases e29 G with r3_5|b3_5
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 78719605739520 3 5 4 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
            · exact Or.inr (fast10 131944234116385 0 1 5 4 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 582661587745 0 1 2 3 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 88543586566945 0 1 2 3 11 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
  · exact Or.inr (fast10 169325383419745 0 7 6 4 5 1 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_732 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b3_11 : G.blue 3 11) (r7_10 : G.red 7 10) (r9_11 : G.red 9 11) (b1_2 : G.blue 1 2) (b5_10 : G.blue 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · rcases e16 G with r1_8|b1_8
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 92786477002785 0 1 8 10 11 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
      · rcases e37 G with r4_7|b4_7
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 290186614305 0 1 8 9 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_0 G r0_7))
          · rcases e58 G with r9_10|b9_10
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 111340326223905 0 1 8 9 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 148861687452705 0 1 8 2 3 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e49 G with r6_9|b6_9
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 92786444009505 0 1 8 10 11 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 92786594445345 0 1 8 10 11 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_0 G r0_7))
                      · exact Or.inr (fast10 92361279039265 0 1 5 10 11 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                  · exact Or.inr (fast10 93011982706465 0 1 5 10 11 3 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
            · rcases e48 G with r6_8|b6_8
              · rcases e38 G with r4_8|b4_8
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 132369018519585 0 1 8 4 5 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                  · exact Or.inr (fast10 95039213093665 0 1 2 3 11 10 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                · exact Or.inr (fast10 95073564443425 0 1 2 3 11 10 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 113838279119905 0 1 5 2 3 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
        · exact Or.inr (fast10 94560591561505 0 1 2 3 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
    · rcases e48 G with r6_8|b6_8
      · rcases e39 G with r4_9|b4_9
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 76373923733760 2 3 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 94865493000225 0 1 4 9 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
            · rcases e43 G with r5_7|b5_7
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 130314475741440 2 3 7 6 8 10 11 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_2 G r2_4))
                · rcases e7 G with r0_9|b0_9
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 149079472484385 0 1 3 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 111686916802305 0 7 6 8 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
                      · rcases e50 G with r6_10|b6_10
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 57794782298145 0 1 11 10 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 4834304489505 0 1 6 10 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_0 G r0_7))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 132393176736000 2 3 7 5 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e15 G with r1_7|b1_7
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167568954381345 0 1 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e52 G with r7_8|b7_8
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 9167996985600 2 3 5 4 9 8 6 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_7 G r7_10) (r7_2 G r2_7))
                                          · rcases e49 G with r6_9|b6_9
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 148732939280640 2 3 4 9 8 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                                              · rcases e58 G with r9_10|b9_10
                                                · rcases e3 G with r0_5|b0_5
                                                  · exact Or.inl (fast9 7100463317025 0 1 7 6 8 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                                  · rcases e17 G with r1_9|b1_9
                                                    · rcases e2 G with r0_4|b0_4
                                                      · exact Or.inl (fast9 130314475733025 0 1 7 6 8 10 11 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_0 G r0_4))
                                                      · rcases e1 G with r0_3|b0_3
                                                        · exact Or.inl (fast9 130314475180065 0 1 7 6 8 10 11 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_0 G r0_3))
                                                        · rcases e25 G with r2_9|b2_9
                                                          · rcases e41 G with r4_11|b4_11
                                                            · exact Or.inl (fast9 113869116997665 0 1 7 5 4 11 10 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_0 G r0_9))
                                                            · rcases e47 G with r5_11|b5_11
                                                              · exact Or.inl (fast9 95211761958945 0 1 7 5 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_0 G r0_9))
                                                              · rcases e4 G with r0_6|b0_6
                                                                · exact Or.inl (fast9 9239430976545 0 1 7 2 3 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                                                · exact Or.inr (fast10 113262759334945 0 1 8 2 3 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                                                          · exact Or.inr (fast10 186105236776225 0 1 8 9 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 186040812266785 0 1 9 8 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 186397291197985 0 1 3 4 5 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 186178351858465 0 1 2 8 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 185836096652065 0 1 2 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 148434948823585 0 1 7 6 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 186106679591440 1 2 8 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 75868859218465 0 1 3 11 10 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e6 G with r0_8|b0_8
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 132393176727585 0 1 7 5 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · exact Or.inr (fast10 148434948823585 0 1 7 6 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e49 G with r6_9|b6_9
                                · rcases e25 G with r2_9|b2_9
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 76511360590080 2 3 7 11 10 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_9 (r9_2 G r2_9))
                                    · exact Or.inr (fast10 94601077080865 0 1 2 3 11 10 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
                                  · exact Or.inr (fast10 76527734044705 0 1 3 11 10 5 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 76527868248865 0 1 2 11 10 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 75911808877345 0 1 2 11 10 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 7985796024865 0 1 8 9 7 6 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                  · exact Or.inr (fast10 76592158552705 0 2 3 11 10 5 4 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_1 G b1_4) b1_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 148435485563425 0 1 4 6 7 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 148721839217185 0 1 8 9 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 148447028419105 0 1 8 6 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 94560843219745 0 1 2 3 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_733 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b3_11 : G.blue 3 11) (r7_10 : G.red 7 10) (b9_11 : G.blue 9 11) (r6_8 : G.red 6 8) (r4_10 : G.red 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e21 G with r2_5|b2_5
  · exact Or.inl (fast9 7921624162560 2 3 9 8 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
  · rcases e15 G with r1_7|b1_7
    · rcases e3 G with r0_5|b0_5
      · exact Or.inl (fast9 8066763866145 0 1 7 3 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
      · rcases e10 G with r1_2|b1_2
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167157275050785 0 1 2 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e53 G with r7_9|b7_9
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 8827601240865 0 1 2 3 7 6 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_4 G r4_10) (r4_0 G r0_4))
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 6629689209360 1 2 3 5 4 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 148732939088400 1 2 3 9 8 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 132325258052385 0 1 2 3 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · exact Or.inr (fast10 149095599911425 0 2 3 5 4 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 141220222638625 0 1 5 4 6 7 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · rcases e52 G with r7_8|b7_8
          · rcases e50 G with r6_10|b6_10
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 132166428729600 2 3 9 8 6 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4))
              · rcases e5 G with r0_7|b0_7
                · rcases e27 G with r2_11|b2_11
                  · rcases e53 G with r7_9|b7_9
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 163855270682880 2 3 5 4 10 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_2 G r2_11))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 129764719368225 0 1 7 6 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 111066042369825 0 1 8 6 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150994675590945 0 1 7 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 169904616776545 0 3 2 4 5 1 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 88375271441185 0 1 2 3 11 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 93013542113280 3 5 4 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 6086848806945 0 1 7 6 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 4987346253345 0 1 7 10 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 6086841103905 0 1 7 6 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 3888354719265 0 1 10 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 92949048225825 0 1 6 10 11 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 3807762481185 0 1 10 4 5 8 9 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_0 G r0_7))
                                    · exact Or.inr (fast10 141244350372385 0 1 6 4 5 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e38 G with r4_8|b4_8
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 75905904279585 0 1 7 11 10 4 5 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 r6_8 (r8_0 G r0_8))
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 57683827064865 0 1 11 10 4 8 9 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_0 G r0_7))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 7736679478305 0 1 3 2 7 6 10 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_4 G r4_10) r4_8 (r8_0 G r0_8))
                                      · rcases e53 G with r7_9|b7_9
                                        · rcases e4 G with r0_6|b0_6
                                          · exact Or.inl (fast9 9239430976545 0 1 7 2 3 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 113495920615680 2 3 9 6 7 11 10 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_2 G r2_8))
                                            · exact Or.inr (fast10 74174261953825 0 1 10 11 2 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                                        · exact Or.inr (fast10 88375271441185 0 1 2 3 11 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 74010985994785 0 1 10 11 9 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 74320125056545 0 1 10 11 3 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                            · exact Or.inr (fast10 73669303424545 0 1 10 11 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 4834304489505 0 1 6 10 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_0 G r0_7))
                          · exact Or.inr (fast10 141400611227425 0 1 5 4 6 7 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 141398969185825 0 1 6 4 5 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                · rcases e44 G with r5_8|b5_8
                  · rcases e18 G with r1_10|b1_10
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 4978679058465 0 1 7 10 4 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 4841326313505 0 1 7 10 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 150994457487120 1 7 6 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 6636538643745 0 1 7 3 2 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 9179224277025 0 1 7 6 9 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 88376090313505 0 1 2 3 11 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 141399506056705 0 7 6 4 5 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 123697896908065 0 1 5 4 2 3 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 73670122296865 0 1 10 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 70740954591745 0 2 3 11 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e6 G with r0_8|b0_8
              · rcases e24 G with r2_8|b2_8
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 76455525875745 0 1 7 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 4437513173025 0 1 7 10 4 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_0 G r0_8))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 76511352751905 0 1 7 11 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 167813085283105 0 1 2 3 5 4 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                · exact Or.inr (fast10 113610620207905 0 1 2 8 9 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 149095599899425 0 1 2 5 4 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 70740135719425 0 2 3 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · rcases e16 G with r1_8|b1_8
      · rcases e8 G with r0_10|b0_10
        · rcases e45 G with r5_9|b5_9
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 9909899388705 0 1 8 6 7 3 2 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 r4_10 (r10_0 G r0_10))
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 150647924090145 0 1 8 6 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e38 G with r4_8|b4_8
                · rcases e6 G with r0_8|b0_8
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 9927112803105 0 1 2 3 7 6 8 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) r4_10 (r10_0 G r0_10))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 150647387219745 0 1 8 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 7229848092705 0 1 8 6 7 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · exact Or.inr (fast10 159017748236065 0 1 7 6 4 5 2 3 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_0 G b0_9))
                  · exact Or.inr (fast10 141399000643105 0 1 5 4 6 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 141245167278625 0 1 7 6 4 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 141219403766305 0 1 7 6 4 5 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 169325669746465 0 1 7 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 141399506056720 1 7 6 4 5 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))

theorem b910_734 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (b3_11 : G.blue 3 11) (r7_10 : G.red 7 10) (b9_11 : G.blue 9 11) (r6_8 : G.red 6 8) (b4_10 : G.blue 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · rcases e43 G with r5_7|b5_7
    · rcases e10 G with r1_2|b1_2
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 298341446160 1 2 3 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_1 G r1_4))
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 132325258052385 0 1 2 3 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
          · exact Or.inr (fast10 141220222638625 0 1 5 4 6 7 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · rcases e23 G with r2_7|b2_7
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 589757117985 0 1 4 5 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e44 G with r5_8|b5_8
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 132167155196160 2 3 9 8 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57764357371425 0 1 11 10 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 74257031788065 0 1 10 11 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 94589197820160 2 3 6 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 9240945434880 2 3 6 5 4 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_2 G r2_7))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 148659929882880 2 3 9 8 5 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e15 G with r1_7|b1_7
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 30979740705 0 1 7 2 3 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 39601984545 0 1 7 2 3 4 5 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_6 r6_8 (r8_0 G r0_8))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 131980922476065 0 1 7 6 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                        · rcases e53 G with r7_9|b7_9
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 589339575585 0 1 7 3 2 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 r5_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                            · rcases e37 G with r4_7|b4_7
                                              · exact Or.inl (fast9 589322022945 0 1 7 4 5 6 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_6 (r6_3 G r3_6) r3_9 (r9_8 G) (r8_0 G r0_8))
                                              · exact Or.inr (fast10 113252251620385 0 1 5 2 3 11 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 95178740876065 0 1 2 3 11 10 6 7 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_4 G b4_9) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 148777771244065 0 1 5 4 9 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 148462310334720 2 3 6 5 4 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                                    · exact Or.inr (fast10 141245167278625 0 1 7 6 4 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 111566137825825 0 1 4 6 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 141245704018465 0 1 4 6 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e15 G with r1_7|b1_7
                            · rcases e49 G with r6_9|b6_9
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 30979740705 0 1 7 2 3 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 131980922476065 0 1 7 6 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167156738184225 0 1 7 2 3 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 589337813025 0 1 7 5 4 3 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e5 G with r0_7|b0_7
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 9179217553185 0 1 7 6 9 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                            · rcases e37 G with r4_7|b4_7
                                              · rcases e21 G with r2_5|b2_5
                                                · exact Or.inl (fast9 39599765025 0 1 7 4 5 2 3 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 r6_8 (r8_0 G r0_8))
                                                · rcases e32 G with r3_8|b3_8
                                                  · rcases e47 G with r5_11|b5_11
                                                    · exact Or.inl (fast9 111070328398080 2 3 6 8 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_2 G r2_7))
                                                    · rcases e16 G with r1_8|b1_8
                                                      · rcases e24 G with r2_8|b2_8
                                                        · rcases e8 G with r0_10|b0_10
                                                          · exact Or.inl (fast9 10411906716705 0 1 7 2 3 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                          · rcases e38 G with r4_8|b4_8
                                                            · rcases e3 G with r0_5|b0_5
                                                              · exact Or.inl (fast9 30980723745 0 1 7 2 3 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                                              · rcases e51 G with r6_11|b6_11
                                                                · exact Or.inl (fast9 131980956029985 0 1 7 2 3 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                · rcases e46 G with r5_10|b5_10
                                                                  · exact Or.inl (fast9 94597786640640 2 3 6 7 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_2 G r2_8))
                                                                  · rcases e57 G with r8_11|b8_11
                                                                    · rcases e7 G with r0_9|b0_9
                                                                      · exact Or.inl (fast9 645055940385 0 1 7 4 5 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                                      · rcases e58 G with r9_10|b9_10
                                                                        · exact Or.inl (fast9 148885846643745 0 1 7 2 3 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                                        · exact Or.inr (fast10 151320411849505 0 1 2 3 4 5 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                                                    · rcases e7 G with r0_9|b0_9
                                                                      · exact Or.inl (fast9 645055940385 0 1 7 4 5 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                                      · exact Or.inr (fast10 141463461905185 0 1 2 3 4 5 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                            · exact Or.inr (fast10 169904614822945 0 1 5 2 3 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                                        · rcases e7 G with r0_9|b0_9
                                                          · exact Or.inl (fast9 632975361825 0 1 8 5 4 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                          · exact Or.inr (fast10 113975550564385 0 1 5 4 3 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_0 G b0_9))
                                                      · rcases e4 G with r0_6|b0_6
                                                        · exact Or.inl (fast9 507767980065 0 1 7 4 5 8 9 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_0 G r0_6))
                                                        · exact Or.inr (fast10 88248870794785 0 1 8 9 11 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_0 G b0_6))
                                                  · exact Or.inr (fast10 151139902968865 0 1 5 2 3 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 185818877949985 0 1 5 6 7 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 94560844202785 0 1 2 3 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 88375270458145 0 1 2 3 11 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                              · rcases e34 G with r3_10|b3_10
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 30979740705 0 1 7 2 3 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167156738184225 0 1 7 2 3 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e32 G with r3_8|b3_8
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 451785741345 0 1 7 2 3 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                                          · rcases e58 G with r9_10|b9_10
                                            · exact Or.inl (fast9 76318079219745 0 1 7 11 10 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_0 G r0_8))
                                            · exact Or.inr (fast10 95039180653345 0 1 2 3 11 10 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 186251374773025 0 1 2 3 8 9 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 74247251318305 0 1 10 11 3 2 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_0 G b0_4))
                                · exact Or.inr (fast10 132353800509985 0 1 4 5 6 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 148434947840545 0 1 7 6 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 141245704018465 0 1 4 6 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e53 G with r7_9|b7_9
                        · rcases e45 G with r5_9|b5_9
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 148668418433280 2 3 9 5 4 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                            · exact Or.inr (fast10 74036780964385 0 1 10 11 9 8 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 74011017452065 0 1 10 11 9 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 92773307095585 0 1 4 10 11 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 141245704018465 0 1 4 6 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · rcases e4 G with r0_6|b0_6
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 3815155721505 0 1 10 7 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                · exact Or.inr (fast10 144542834924065 0 1 10 4 5 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 88403488621345 0 1 2 3 11 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_0 G b0_6))
        · rcases e7 G with r0_9|b0_9
          · rcases e16 G with r1_8|b1_8
            · rcases e8 G with r0_10|b0_10
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 150647387219745 0 1 8 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 628194969345 0 8 6 7 5 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 150647924090145 0 1 8 6 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 10412347318305 0 1 4 5 7 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 632775804705 0 1 8 6 7 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 632776261665 0 1 8 6 7 5 4 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_0 G r0_9))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 74184168333345 0 1 10 11 7 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 150858350526465 0 6 9 8 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 111534264289825 0 1 5 4 10 11 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 74039196846625 0 1 10 11 9 8 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                · exact Or.inr (fast10 141245704018465 0 1 4 6 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 111053261535265 0 1 5 4 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 169326488618785 0 1 5 4 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 94848313395745 0 1 8 9 11 10 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
          · exact Or.inr (fast10 159018567108385 0 1 5 4 6 7 2 3 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_0 G b0_9))
    · exact Or.inr (fast10 148435230956065 0 1 5 7 6 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · rcases e22 G with r2_6|b2_6
    · rcases e43 G with r5_7|b5_7
      · rcases e17 G with r1_9|b1_9
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167333905581345 0 1 9 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 113903941985040 1 3 2 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
            · exact Or.inr (fast10 149095500362305 0 2 3 1 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 76527735026305 0 2 3 11 10 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 148435230956065 0 1 5 7 6 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 141399000643105 0 1 5 4 6 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))

theorem b910_735 (b0_2 : G.blue 0 2) (_b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r3_10 : G.red 3 10) (r2_9 : G.red 2 9) (r0_10 : G.red 0 10) (_b1_6 : G.blue 1 6) (r9_11 : G.red 9 11) (b5_6 : G.blue 5 6) (r3_4 : G.red 3 4) (r5_7 : G.red 5 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · exact Or.inl (fast9 10411844132865 0 6 7 5 4 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
  · rcases e12 G with r1_4|b1_4
    · exact Or.inl (fast9 10412347318305 0 1 4 5 7 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
    · rcases e15 G with r1_7|b1_7
      · exact Or.inl (fast9 10411810578465 0 1 7 5 4 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 151141060055040 3 4 5 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
        · rcases e40 G with r4_10|b4_10
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 144656232096000 2 3 10 4 5 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_2 G r2_9))
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 5723202658560 2 3 9 8 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6))
              · rcases e32 G with r3_8|b3_8
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 10411541026305 0 7 5 4 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 130331592433920 2 3 7 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 10103381578785 0 1 9 2 3 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 113903342526720 2 3 7 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                          · rcases e35 G with r3_11|b3_11
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 8350546141440 2 3 6 7 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                              · exact Or.inr (fast10 71096038815760 1 5 4 11 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 87998128744225 0 1 5 4 11 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 167635346194465 0 1 4 5 6 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                · rcases e47 G with r5_11|b5_11
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 130396016943360 2 3 7 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                    · exact Or.inr (fast10 123181360978465 0 1 4 5 6 7 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 87997022444065 0 1 4 5 11 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · rcases e30 G with r3_6|b3_6
            · rcases e24 G with r2_8|b2_8
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 132393496224000 2 3 6 7 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                · exact Or.inr (fast10 76455693647905 0 1 7 11 10 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
              · exact Or.inr (fast10 111091345787425 0 1 5 4 10 11 7 6 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_2 G b2_8) (b2_0 G b0_2))
            · exact Or.inr (fast10 111052691118625 0 1 5 4 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))

theorem b910_736 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r3_10 : G.red 3 10) (r2_9 : G.red 2 9) (r0_10 : G.red 0 10) (b1_6 : G.blue 1 6) (r9_11 : G.red 9 11) (b5_6 : G.blue 5 6) (r3_4 : G.red 3 4) (b5_7 : G.blue 5 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · rcases e3 G with r0_5|b0_5
    · exact Or.inl (fast9 94845772787745 0 1 8 9 11 10 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) (r5_0 G r0_5))
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 94848061304865 0 1 8 9 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_0 G r0_6))
      · rcases e47 G with r5_11|b5_11
        · exact Or.inl (fast9 150920863567905 0 1 8 9 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e24 G with r2_8|b2_8
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 150647705981985 0 1 8 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 151127014659105 0 1 8 2 3 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_4 r4_9 r9_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e32 G with r3_8|b3_8
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 151128088008225 0 1 8 7 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 10185380750625 0 1 8 9 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 151004510421025 0 1 5 4 9 8 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                · exact Or.inr (fast10 516557281825 0 1 5 7 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · rcases e58 G with r9_10|b9_10
            · rcases e45 G with r5_9|b5_9
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 150920861478945 0 1 8 9 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 151127014528545 0 1 8 4 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 140761550321185 0 1 5 4 8 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · rcases e19 G with r1_11|b1_11
                · rcases e26 G with r2_10|b2_10
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 10183376332065 0 1 8 9 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 95147541924385 0 1 6 7 11 10 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                  · exact Or.inr (fast10 148733009331745 0 1 5 9 8 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 53366134016545 0 1 11 7 6 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
            · exact Or.inr (fast10 113839520614945 0 1 5 6 7 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
  · rcases e39 G with r4_9|b4_9
    · rcases e4 G with r0_6|b0_6
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 6895723311105 0 5 4 9 8 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) r3_7 (r7_6 G) (r6_0 G r0_6))
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 6895721213985 0 1 4 9 8 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) r3_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 3661610645025 0 1 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 10411845238785 0 6 7 3 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
              · exact Or.inr (fast10 73668730788385 0 1 10 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · rcases e15 G with r1_7|b1_7
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 6005179564065 0 1 7 3 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 10411873162785 0 1 7 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e40 G with r4_10|b4_10
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 10330268796705 0 1 7 6 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 151046215648545 0 1 7 3 2 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 10403216639265 0 1 7 3 2 8 9 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 140752364065825 0 1 8 2 3 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 111052691118625 0 1 5 4 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · rcases e29 G with r3_5|b3_5
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 10411006378785 0 1 2 3 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 10411005138465 0 1 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e46 G with r5_10|b5_10
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 95177355567360 2 3 7 6 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_2 G r2_9))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 7237900181760 2 3 7 6 8 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_2 G r2_9))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e35 G with r3_11|b3_11
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 63084488508705 0 1 11 3 2 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 8350261920000 2 6 7 3 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                            · rcases e32 G with r3_8|b3_8
                              · rcases e11 G with r1_3|b1_3
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 8065957573665 0 1 3 2 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 10412410417185 0 1 3 6 7 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                      · rcases e52 G with r7_8|b7_8
                                        · exact Or.inl (fast9 151141308444705 0 1 3 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e54 G with r7_10|b7_10
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 7079525363745 0 1 3 6 7 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                            · rcases e7 G with r0_9|b0_9
                                              · exact Or.inl (fast9 7216962220065 0 1 3 6 7 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                                              · rcases e40 G with r4_10|b4_10
                                                · rcases e50 G with r6_10|b6_10
                                                  · rcases e47 G with r5_11|b5_11
                                                    · exact Or.inl (fast9 150976698135585 0 1 3 2 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                                    · rcases e26 G with r2_10|b2_10
                                                      · rcases e18 G with r1_10|b1_10
                                                        · rcases e5 G with r0_7|b0_7
                                                          · exact Or.inl (fast9 9142114071585 0 1 3 2 9 4 5 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                                          · rcases e6 G with r0_8|b0_8
                                                            · exact Or.inl (fast9 9178352858145 0 1 3 2 9 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                            · rcases e27 G with r2_11|b2_11
                                                              · exact Or.inl (fast9 98268860593185 0 1 3 2 11 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                              · exact Or.inr (fast10 71096864211745 0 1 2 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                                        · exact Or.inr (fast10 74395399094305 0 1 10 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 93084967174945 0 1 2 10 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 130470457311265 0 1 4 5 6 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 111778792210465 0 1 5 4 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                          · rcases e45 G with r5_9|b5_9
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 10309087997985 0 1 3 7 6 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
                                              · exact Or.inr (fast10 113539701932065 0 1 8 9 6 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 167497185820705 0 1 4 5 9 8 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 151075479171105 0 1 3 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e45 G with r5_9|b5_9
                                          · rcases e40 G with r4_10|b4_10
                                            · rcases e50 G with r6_10|b6_10
                                              · rcases e6 G with r0_8|b0_8
                                                · exact Or.inl (fast9 9178352858145 0 1 3 2 9 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                · rcases e53 G with r7_9|b7_9
                                                  · exact Or.inl (fast9 10309940293665 0 1 3 4 5 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                                                  · exact Or.inr (fast10 663664083745 0 1 2 3 6 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 129744613557025 0 1 2 3 6 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 111052691118625 0 1 5 4 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 106133030847265 0 1 2 3 6 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 92387021554465 0 1 2 10 11 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 7928518628385 0 1 9 2 3 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 151131312510465 0 4 5 8 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 115964120286465 0 4 5 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                          · exact Or.inr (fast10 158555283261985 0 1 9 8 5 4 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 111052730217505 0 1 3 2 10 11 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 8068502135040 2 3 5 4 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7))
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 113548602839040 3 5 4 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7))
                                        · rcases e45 G with r5_9|b5_9
                                          · rcases e44 G with r5_8|b5_8
                                            · exact Or.inl (fast9 6142683521280 2 3 7 6 10 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_9 (r9_2 G r2_9))
                                            · exact Or.inr (fast10 123181366653985 0 1 3 2 6 7 11 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 106134356230945 0 1 2 6 7 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 129744613553185 0 1 3 2 6 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 76375660892160 3 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7))
                                  · exact Or.inr (fast10 87997021461025 0 1 5 4 11 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 516843346465 0 1 4 5 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 6151272341760 2 3 7 6 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                            · exact Or.inr (fast10 140760946350625 0 1 5 4 8 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 148435517020705 0 1 4 5 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 113839622520865 0 1 4 5 7 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                · rcases e35 G with r3_11|b3_11
                  · rcases e49 G with r6_9|b6_9
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 10412445876225 0 5 4 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 151075479171105 0 1 3 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e26 G with r2_10|b2_10
                              · rcases e7 G with r0_9|b0_9
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 10412443840545 0 1 3 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 10337990817825 0 1 3 5 4 9 8 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 94577771414305 0 1 2 8 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 149161334997025 0 1 4 6 7 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 151139903680545 0 1 3 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 92387339076385 0 1 2 10 11 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 105576615461665 0 1 2 3 8 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 148436660073025 0 2 3 1 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 150847846901505 0 8 9 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 167413621852705 0 1 8 9 6 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                      · exact Or.inr (fast10 111714117025825 0 1 4 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 148435485563425 0 1 4 6 7 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · rcases e58 G with r9_10|b9_10
            · rcases e50 G with r6_10|b6_10
              · rcases e57 G with r8_11|b8_11
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 6142683521280 2 3 7 6 10 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_9 (r9_2 G r2_9))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 95178744602880 2 3 4 5 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_2 G r2_9))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 10309937087745 0 5 4 3 2 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 10309934990625 0 1 4 3 2 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 6005246664960 2 3 7 6 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 163244814766080 3 4 5 10 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_3 G r3_11))
                                  · exact Or.inr (fast10 140752357530145 0 1 8 5 4 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 113251115571745 0 1 4 6 7 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 148436657853985 0 1 4 5 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 289214536225 0 1 8 9 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 70383080806945 0 1 8 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 75867217173025 0 1 7 11 10 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 111340324690465 0 1 8 9 10 11 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · rcases e27 G with r2_11|b2_11
      · rcases e29 G with r3_5|b3_5
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 115964117206305 0 1 4 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
          · rcases e30 G with r3_6|b3_6
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 115964922316065 0 1 7 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e32 G with r3_8|b3_8
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 115964955870465 0 6 7 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 8350547124480 2 3 6 7 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 8065957573665 0 1 3 2 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 151066951825185 0 1 3 6 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e58 G with r9_10|b9_10
                              · rcases e50 G with r6_10|b6_10
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 8068498732065 0 1 3 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 10264980698145 0 1 3 2 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 10266985116705 0 1 3 2 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_0 G r0_10))
                                      · rcases e40 G with r4_10|b4_10
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 8065958556705 0 1 3 2 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 115792326177825 0 1 3 2 9 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 r9_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                                            · rcases e24 G with r2_8|b2_8
                                              · rcases e23 G with r2_7|b2_7
                                                · exact Or.inl (fast9 10476834534945 0 1 3 6 7 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                · rcases e26 G with r2_10|b2_10
                                                  · rcases e54 G with r7_10|b7_10
                                                    · rcases e22 G with r2_6|b2_6
                                                      · exact Or.inl (fast9 151139966268705 0 1 3 6 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_2 G r2_6) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                                      · exact Or.inr (fast10 123435370220065 0 1 8 9 4 5 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 167424110559265 0 1 4 9 8 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 150931425659425 0 1 4 9 8 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 88550471567905 0 1 6 7 11 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                        · rcases e35 G with r3_11|b3_11
                                          · rcases e45 G with r5_9|b5_9
                                            · exact Or.inl (fast9 151045415384865 0 1 3 4 5 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                                            · exact Or.inr (fast10 148733009723425 0 1 5 9 8 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 141035821046305 0 1 4 9 8 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 150922909253665 0 1 8 9 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                              · exact Or.inr (fast10 113839622520865 0 1 4 5 7 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                        · exact Or.inr (fast10 436384248385 0 2 3 1 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 148724422869025 0 1 8 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 516557281825 0 1 5 7 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 289782733345 0 1 8 9 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 289751276065 0 1 8 9 4 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 158619708754465 0 1 8 9 4 5 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_0 G b0_2))

theorem b910_737 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r3_10 : G.red 3 10) (r2_9 : G.red 2 9) (r0_10 : G.red 0 10) (b1_6 : G.blue 1 6) (r9_11 : G.red 9 11) (b5_6 : G.blue 5 6) (b3_4 : G.blue 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · rcases e18 G with r1_10|b1_10
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 3661610645025 0 1 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
      · rcases e57 G with r8_11|b8_11
        · rcases e37 G with r4_7|b4_7
          · exact Or.inl (fast9 130396017926400 2 3 7 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 151076279960865 0 1 7 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e50 G with r6_10|b6_10
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 6151272341760 2 3 7 6 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                · rcases e45 G with r5_9|b5_9
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 3780989509665 0 1 10 6 7 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 10241219715105 0 1 4 5 9 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 6005245681920 2 3 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 8316507931425 0 1 2 3 7 6 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) r5_9 (r9_0 G r0_9))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 3935884572705 0 1 10 8 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 127098081533985 0 1 10 6 7 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 140760946350625 0 1 5 4 8 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 113251110656545 0 1 5 6 7 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 164343507329280 2 3 7 6 10 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) r5_9 (r9_8 G) r8_11 (r11_2 G r2_11))
                              · exact Or.inr (fast10 88687904323105 0 1 6 7 11 2 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 148870448545825 0 1 5 4 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 443259853345 0 1 7 6 5 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 75867216189985 0 1 7 11 10 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · rcases e39 G with r4_9|b4_9
          · rcases e24 G with r2_8|b2_8
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 151140704470305 0 1 7 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e7 G with r0_9|b0_9
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 74287448881185 0 1 10 11 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 3942787859745 0 1 10 3 2 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 87987832003105 0 1 6 7 11 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 141465323057665 0 2 3 4 5 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 140770140247585 0 1 5 4 3 2 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 88468861000225 0 1 6 7 11 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 73668729805345 0 1 10 11 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 92360708495905 0 1 5 10 11 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_738 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r3_10 : G.red 3 10) (r2_9 : G.red 2 9) (r0_10 : G.red 0 10) (b1_6 : G.blue 1 6) (b9_11 : G.blue 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e44 G with r5_8|b5_8
  · rcases e12 G with r1_4|b1_4
    · exact Or.inl (fast9 10329400772385 0 1 4 5 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
    · rcases e46 G with r5_10|b5_10
      · rcases e24 G with r2_8|b2_8
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 95211714781440 2 3 7 6 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_2 G r2_9))
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 10338799994145 0 1 7 3 2 9 8 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_0 G r0_10))
            · rcases e38 G with r4_8|b4_8
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 9922222179585 0 6 7 3 2 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                · rcases e32 G with r3_8|b3_8
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 10127541752865 0 1 9 2 3 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 10264980701985 0 1 2 3 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 10265517569025 0 7 3 2 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 6151272341760 2 3 7 6 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                              · rcases e35 G with r3_11|b3_11
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 10183376332065 0 1 8 9 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 10264980698145 0 1 3 2 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 132378022392385 0 2 3 1 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 167128574870305 0 1 2 3 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 10047346663680 2 9 8 6 7 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_2 G r2_10))
                                  · exact Or.inr (fast10 141244381829665 0 1 5 4 6 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e45 G with r5_9|b5_9
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 10265517569025 0 7 3 2 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 10273568535585 0 1 3 2 9 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_0 G r0_10))
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 7237900181760 2 3 7 6 8 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_2 G r2_9))
                                      · exact Or.inr (fast10 111534546629665 0 1 3 2 10 11 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 149096333596225 0 6 7 1 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 151115008379425 0 1 7 6 4 5 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                            · exact Or.inr (fast10 151139986442785 0 1 5 4 6 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 10047913754880 2 9 8 4 5 6 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_2 G r2_10))
                          · exact Or.inr (fast10 148436656870945 0 1 5 4 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 70576353352225 0 1 9 11 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 106069921864225 0 1 4 6 7 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · rcases e28 G with r3_4|b3_4
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 8350261920000 2 6 7 3 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                  · exact Or.inr (fast10 123581395896865 0 1 5 4 8 9 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                · exact Or.inr (fast10 88404436490785 0 1 6 7 11 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 123735410739745 0 1 5 4 6 7 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
      · rcases e28 G with r3_4|b3_4
        · rcases e6 G with r0_8|b0_8
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 150643414421505 0 8 5 4 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e32 G with r3_8|b3_8
              · rcases e30 G with r3_6|b3_6
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 10411873162785 0 1 7 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 150643129217025 0 8 5 4 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e24 G with r2_8|b2_8
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 10136130573345 0 1 9 2 3 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 150849535898625 0 8 9 2 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 76074765978145 0 1 9 11 10 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                        · exact Or.inr (fast10 123735410739745 0 1 5 4 6 7 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                    · exact Or.inr (fast10 148434948823585 0 1 7 6 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 111052692101665 0 1 4 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 111566074911265 0 1 4 5 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · rcases e22 G with r2_6|b2_6
            · rcases e53 G with r7_9|b7_9
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 10411873166625 0 1 7 6 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · exact Or.inr (fast10 149096373747745 0 1 7 6 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 130406000361505 0 1 6 4 5 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e37 G with r4_7|b4_7
              · rcases e11 G with r1_3|b1_3
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 10273569518625 0 1 3 2 9 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_0 G r0_10))
                  · exact Or.inr (fast10 93022133420065 0 1 5 10 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 149095501345345 0 2 3 1 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 149096625405985 0 1 6 7 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 92360708495905 0 1 5 10 11 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
  · rcases e20 G with r2_4|b2_4
    · rcases e29 G with r3_5|b3_5
      · rcases e35 G with r3_11|b3_11
        · rcases e30 G with r3_6|b3_6
          · rcases e26 G with r2_10|b2_10
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 10411873162785 0 1 7 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 113903609729280 2 4 5 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                · rcases e24 G with r2_8|b2_8
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 151066884928545 0 1 4 2 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 113902603096320 2 4 5 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 150839258084385 0 1 9 2 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 150645984556065 0 1 8 2 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 10412698517760 2 4 5 3 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e32 G with r3_8|b3_8
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 151066887025665 0 5 4 2 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 8350862557440 2 4 5 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                        · exact Or.inr (fast10 113538947940385 0 1 8 9 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 517095004705 0 1 4 5 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 362509015585 0 1 5 8 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 150847848018945 0 8 9 2 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 149096655880225 0 1 5 7 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 158910374021665 0 1 7 6 4 5 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_0 G b0_2))
                  · exact Or.inr (fast10 123735410739745 0 1 5 4 6 7 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
            · exact Or.inr (fast10 151139954985505 0 1 6 4 5 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
          · exact Or.inr (fast10 105915909970465 0 1 5 8 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 141244350372385 0 1 6 4 5 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 88404444355105 0 1 6 7 11 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 88404444908065 0 1 6 7 11 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))

theorem b910_739 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r3_10 : G.red 3 10) (r2_9 : G.red 2 9) (b0_10 : G.blue 0 10) (r1_3 : G.red 1 3) (r4_9 : G.red 4 9) (b5_6 : G.blue 5 6) (r2_8 : G.red 2 8) (_b0_5 : G.blue 0 5) (b6_11 : G.blue 6 11) (r7_9 : G.red 7 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · exact Or.inl (fast9 132255739879680 2 3 7 9 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
  · rcases e9 G with r0_11|b0_11
    · rcases e14 G with r1_6|b1_6
      · exact Or.inl (fast9 167156956288545 0 1 6 7 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e28 G with r3_4|b3_4
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 167568987931905 0 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 167568954377505 0 1 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 167499429983265 0 1 3 2 9 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 167361990907425 0 1 9 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                · exact Or.inr (fast10 169550400520225 0 1 9 8 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 169327061119585 0 2 3 4 5 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e59 G with r9_11|b9_11
      · rcases e4 G with r0_6|b0_6
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 53075209385505 0 1 11 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 3807639520545 0 1 10 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 94865241157665 0 1 3 9 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 111551189102625 0 1 3 8 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                · exact Or.inr (fast10 73703623793185 0 1 10 11 5 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · rcases e2 G with r0_4|b0_4
          · exact Or.inl (fast9 130313603331105 0 1 3 2 8 10 11 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_0 G r0_4))
          · rcases e38 G with r4_8|b4_8
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 149079124680960 2 3 7 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
              · rcases e49 G with r6_9|b6_9
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 9179225268480 2 3 7 6 9 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_2 G r2_8))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 111549705888000 2 3 7 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 505061717025 0 1 3 2 8 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 132393524539425 0 1 3 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 76512560881920 2 3 4 11 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_2 G r2_9))
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 94865244426240 3 4 5 9 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 113628527796480 2 3 7 6 9 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_2 G r2_4))
                                    · exact Or.inr (fast10 169327059035425 0 1 5 4 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 151132752061200 1 3 2 8 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_1 G r1_10))
                                  · exact Or.inr (fast10 74330155712545 0 1 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 176285194596865 0 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 169327059162145 0 1 5 2 3 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e17 G with r1_9|b1_9
                      · rcases e45 G with r5_9|b5_9
                        · rcases e7 G with r0_9|b0_9
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57823145252385 0 1 11 10 3 2 8 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_4 G r4_8) r4_9 (r9_0 G r0_9))
                            · rcases e58 G with r9_10|b9_10
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 132581345866785 0 1 3 2 8 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 573654316065 0 1 3 2 8 4 5 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 645059265825 0 1 7 3 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 149078319378465 0 1 3 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 113250578831905 0 1 7 6 4 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 6141812097825 0 1 2 3 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 169327029797665 0 1 2 3 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 87997273119265 0 1 5 4 11 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 186398983585825 0 1 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 76510556267280 1 3 2 11 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_1 G r1_9))
                            · exact Or.inr (fast10 57902724678145 0 2 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e12 G with r1_4|b1_4
                            · rcases e18 G with r1_10|b1_10
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 505061717025 0 1 3 2 8 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 150922550472720 1 4 8 9 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_1 G r1_10))
                                  · exact Or.inr (fast10 141035572337185 0 1 5 9 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 74111965069345 0 1 10 11 5 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                            · exact Or.inr (fast10 169696175521825 0 1 4 5 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 92395319368225 0 1 5 10 11 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 169549612122145 0 1 9 8 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e32 G with r3_8|b3_8
                  · rcases e16 G with r1_8|b1_8
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 111551189099280 1 3 2 8 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 6142683521280 2 3 7 6 10 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_9 (r9_2 G r2_9))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 573653333025 0 1 3 2 8 5 4 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_0 G r0_7))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 151131314856720 1 3 2 8 5 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_1 G r1_10))
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 111551192371200 3 4 5 8 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6))
                                  · exact Or.inr (fast10 73668762245665 0 1 10 11 7 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 92360645581345 0 1 6 10 11 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · rcases e29 G with r3_5|b3_5
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 151122724930320 1 8 2 3 5 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_1 G r1_10))
                            · exact Or.inr (fast10 74184128069665 0 1 10 11 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 169760851505665 0 2 3 5 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169614792589345 0 1 8 9 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 70885586278945 0 1 5 11 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e58 G with r9_10|b9_10
              · rcases e49 G with r6_9|b6_9
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 7102131090465 0 1 3 2 8 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 132393524539425 0 1 3 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 132393176736000 2 3 7 5 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                        · rcases e17 G with r1_9|b1_9
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 3936203334945 0 1 10 8 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 151003332618000 1 3 7 6 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_1 G r1_10))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 6971856033825 0 1 6 7 9 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 169477384962145 0 9 8 4 5 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 71095440401665 0 6 7 11 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 71096296022785 0 3 2 11 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 123189949929505 0 1 5 4 6 7 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 169550400520225 0 1 9 8 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e29 G with r3_5|b3_5
                        · rcases e23 G with r2_7|b2_7
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 130382322742305 0 1 3 2 8 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_0 G r0_9))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 619607254305 0 1 6 7 2 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 149079657034785 0 1 3 2 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e45 G with r5_9|b5_9
                                    · rcases e30 G with r3_6|b3_6
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 57795093222945 0 1 11 10 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 8350825723425 0 1 3 6 7 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 150656299305505 0 1 5 4 8 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 73695062497825 0 1 10 11 4 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 169623411884065 0 1 5 9 8 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 87997273119265 0 1 5 4 11 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e28 G with r3_4|b3_4
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 9317231304960 2 3 4 5 7 6 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8))
                                · rcases e35 G with r3_11|b3_11
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 132393524732160 2 3 4 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                    · rcases e30 G with r3_6|b3_6
                                      · rcases e45 G with r5_9|b5_9
                                        · rcases e41 G with r4_11|b4_11
                                          · exact Or.inl (fast9 130382322742305 0 1 3 2 8 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_0 G r0_9))
                                          · rcases e1 G with r0_3|b0_3
                                            · rcases e19 G with r1_11|b1_11
                                              · exact Or.inl (fast9 57814555325985 0 1 11 10 8 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_4 r4_9 (r9_0 G r0_9))
                                              · rcases e12 G with r1_4|b1_4
                                                · exact Or.inl (fast9 149078315058465 0 1 4 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                · rcases e17 G with r1_9|b1_9
                                                  · rcases e15 G with r1_7|b1_7
                                                    · exact Or.inl (fast9 149079120168225 0 1 7 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                    · rcases e14 G with r1_6|b1_6
                                                      · exact Or.inl (fast9 149078365193505 0 1 6 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                      · rcases e48 G with r6_8|b6_8
                                                        · exact Or.inl (fast9 149079472484385 0 1 3 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                        · exact Or.inr (fast10 73699899607585 0 1 10 11 5 4 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 169550400520225 0 1 9 8 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 73669550647585 0 1 10 11 4 5 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 169623411884065 0 1 5 9 8 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169327025481505 0 1 5 4 6 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169326488618785 0 1 5 4 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 169326807373345 0 1 5 4 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 175945637193505 0 1 5 4 8 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 73668730788385 0 1 10 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 74394579238945 0 1 10 11 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 169760850706465 0 1 5 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 148870448545825 0 1 5 4 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
      · rcases e32 G with r3_8|b3_8
        · rcases e48 G with r6_8|b6_8
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 167432152949520 1 3 2 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e29 G with r3_5|b3_5
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 130383195152640 2 3 7 6 8 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_2 G r2_9))
                · rcases e16 G with r1_8|b1_8
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 573210965025 0 1 3 2 8 6 7 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_0 G r0_4))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 496225370145 0 1 8 3 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 7237900181760 2 3 7 6 8 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_2 G r2_9))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 444936302625 0 1 3 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 167432155238400 3 5 4 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_3 G r3_11))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 10267240177680 1 3 5 4 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_1 G r1_10))
                                · exact Or.inr (fast10 144038007511585 0 1 10 5 4 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 167432155238400 3 5 4 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_3 G r3_11))
                          · exact Or.inr (fast10 148435767695905 0 1 5 4 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 7237900181760 2 3 7 6 8 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_2 G r2_9))
                      · exact Or.inr (fast10 99245547323425 0 1 8 9 11 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 99246367178785 0 1 8 9 11 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_0 G b0_10))
              · rcases e52 G with r7_8|b7_8
                · rcases e6 G with r0_8|b0_8
                  · rcases e54 G with r7_10|b7_10
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 132323647829025 0 1 3 2 9 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 9178352858145 0 1 3 2 9 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 94598667973665 0 1 3 2 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 573210965025 0 1 3 2 8 6 7 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_0 G r0_4))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 9180324836385 0 1 3 2 9 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 451785737505 0 1 7 3 2 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 53220105820705 0 1 11 7 6 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 113250578831905 0 1 7 6 4 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57176056371745 0 1 11 10 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 141400897565185 0 2 3 5 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 169906309169185 0 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e37 G with r4_7|b4_7
            · rcases e29 G with r3_5|b3_5
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 167569494646800 1 3 5 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e35 G with r3_11|b3_11
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 57610695287040 2 3 11 10 8 9 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_2 G r2_6))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 436090647585 0 1 3 2 8 9 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 6895721456400 1 3 2 9 8 10 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_7 (r7_6 G) (r6_1 G r1_6))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 8350862680320 2 3 5 4 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 8068365038625 0 1 3 2 9 8 10 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_4 G r4_10) r4_7 (r7_0 G r0_7))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 57825298817280 2 3 11 10 4 5 8 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_7 G r7_8) r7_9 (r9_2 G r2_9))
                                    · rcases e30 G with r3_6|b3_6
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 150849284501760 2 8 9 4 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_2 G r2_10))
                                        · exact Or.inr (fast10 151139986442785 0 1 5 4 6 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 105915909970465 0 1 5 8 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 169327059031585 0 1 5 4 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169906309169185 0 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 111566224886305 0 1 5 4 10 11 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_0 G b0_2))
                  · exact Or.inr (fast10 141244381829665 0 1 5 4 6 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 169904716460545 0 2 3 5 4 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169906057510945 0 1 5 4 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 106068599675425 0 1 5 4 6 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_740 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r3_10 : G.red 3 10) (r2_9 : G.red 2 9) (b0_10 : G.blue 0 10) (r1_3 : G.red 1 3) (r4_9 : G.red 4 9) (_b5_6 : G.blue 5 6) (_r2_8 : G.red 2 8) (b0_5 : G.blue 0 5) (b6_11 : G.blue 6 11) (b7_9 : G.blue 7 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e44 G with r5_8|b5_8
  · rcases e57 G with r8_11|b8_11
    · rcases e2 G with r0_4|b0_4
      · rcases e50 G with r6_10|b6_10
        · exact Or.inl (fast9 6628301156385 0 1 3 7 6 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 76428943648545 0 1 8 11 10 3 2 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_0 G r0_4))
          · exact Or.inr (fast10 113538947940385 0 1 8 9 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · rcases e16 G with r1_8|b1_8
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 158707639268385 0 1 3 2 9 4 5 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_11 (r11_0 G r0_11))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 6142683521280 2 3 7 6 10 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_9 (r9_2 G r2_9))
            · rcases e32 G with r3_8|b3_8
              · rcases e6 G with r0_8|b0_8
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 141119748191265 0 1 3 2 9 4 5 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_0 G r0_8))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 427504791585 0 1 8 5 4 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 9178352858145 0 1 3 2 9 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 132323647829025 0 1 3 2 9 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 520815662625 0 1 6 7 3 2 9 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_4 G r4_9) r4_8 (r8_0 G r0_8))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 315552509985 0 1 3 9 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                  · rcases e28 G with r3_4|b3_4
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 376212698145 0 1 3 2 9 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 246831931425 0 1 9 4 5 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 645410599440 1 2 3 7 6 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_1 G r1_9))
                                          · exact Or.inr (fast10 169327061254945 0 1 2 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 129743533414945 0 1 5 7 6 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 169833831596065 0 1 5 4 6 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 186253273464865 0 1 5 4 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e48 G with r6_8|b6_8
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 315552509985 0 1 3 9 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                          · rcases e35 G with r3_11|b3_11
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 9178352858145 0 1 3 2 9 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 378115863585 0 1 3 2 9 4 5 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_0 G r0_6))
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 53227538564385 0 1 11 3 2 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                                      · rcases e52 G with r7_8|b7_8
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 453241024545 0 1 3 5 4 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 148472728991265 0 1 3 5 4 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                            · exact Or.inr (fast10 113457274358305 0 1 9 6 7 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 186042286538785 0 1 9 8 7 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 129949696563745 0 1 9 7 6 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 186253273464865 0 1 5 4 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 140944812186145 0 1 9 7 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 169833831596065 0 1 5 4 6 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 150840416799265 0 1 9 7 6 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (fast10 130406031818785 0 1 5 4 6 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 169760598917185 0 4 5 1 8 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 169841884659745 0 1 5 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
  · rcases e12 G with r1_4|b1_4
    · rcases e41 G with r4_11|b4_11
      · rcases e26 G with r2_10|b2_10
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 151067757584640 2 3 7 6 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_2 G r2_10))
          · exact Or.inr (fast10 169833831596065 0 1 5 4 6 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 150995601459745 0 1 5 8 9 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
      · exact Or.inr (fast10 169687299653665 0 1 5 8 9 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 169760600031265 0 1 4 5 8 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_741 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (_r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r3_10 : G.red 3 10) (r2_9 : G.red 2 9) (b0_10 : G.blue 0 10) (r1_3 : G.red 1 3) (r4_9 : G.red 4 9) (_b5_6 : G.blue 5 6) (b2_8 : G.blue 2 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e59 G with r9_11|b9_11
  · rcases e45 G with r5_9|b5_9
    · rcases e28 G with r3_4|b3_4
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 130041278238720 3 4 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7))
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 94865496084480 3 4 5 9 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7))
          · rcases e20 G with r2_4|b2_4
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 4831848183585 0 1 3 10 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167568149394465 0 1 3 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 132392367240225 0 1 3 2 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e53 G with r7_9|b7_9
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 76375407079680 2 4 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_3 G r3_4) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 483341448225 0 1 3 2 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 6006663029520 1 3 2 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 7179306611745 0 1 3 2 4 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 76373109061665 0 1 3 11 10 8 9 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) r2_4 (r4_0 G r0_4))
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 6005245681920 2 3 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                                        · rcases e30 G with r3_6|b3_6
                                          · rcases e52 G with r7_8|b7_8
                                            · exact Or.inl (fast9 132376311701760 2 3 6 7 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4))
                                            · rcases e26 G with r2_10|b2_10
                                              · exact Or.inl (fast9 10412698517760 2 4 5 3 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                              · exact Or.inr (fast10 185849227773985 0 1 5 4 6 7 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                                          · rcases e7 G with r0_9|b0_9
                                            · rcases e38 G with r4_8|b4_8
                                              · exact Or.inl (fast9 149078315185185 0 1 3 2 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                              · exact Or.inr (fast10 175945888855585 0 1 5 4 8 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                            · rcases e47 G with r5_11|b5_11
                                              · exact Or.inl (fast9 130039539114240 2 3 7 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                              · exact Or.inr (fast10 71096039667745 0 1 5 11 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 169352828568865 0 1 5 3 2 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 186397372974625 0 1 5 4 6 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 111095640754465 0 1 5 4 10 11 7 6 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 169833831596065 0 1 5 4 6 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 123189949925665 0 1 5 4 6 7 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_0 G b0_8))
            · exact Or.inr (fast10 169352828814625 0 1 5 4 2 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e16 G with r1_8|b1_8
        · rcases e7 G with r0_9|b0_9
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 113903690330145 0 1 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 149079472484385 0 1 3 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
              · exact Or.inr (fast10 169354993096225 0 1 5 4 3 2 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_6 G b6_8) b6_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169477379871745 0 9 8 2 3 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 169339940918305 0 1 8 2 3 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 169614824047105 0 2 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
  · exact Or.inr (fast10 123735410739745 0 1 5 4 6 7 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))

theorem b910_742 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r3_10 : G.red 3 10) (r2_9 : G.red 2 9) (b0_10 : G.blue 0 10) (r1_3 : G.red 1 3) (b4_9 : G.blue 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e48 G with r6_8|b6_8
  · rcases e44 G with r5_8|b5_8
    · rcases e2 G with r0_4|b0_4
      · rcases e41 G with r4_11|b4_11
        · exact Or.inl (fast9 148803437540385 0 1 3 2 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167144645095425 0 4 5 8 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e30 G with r3_6|b3_6
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57204779077665 0 1 11 10 3 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_6 r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 443195933985 0 1 7 3 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 8065957573665 0 1 3 2 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 373771809825 0 1 3 2 9 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 31516603425 0 1 3 2 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 57658196757025 0 1 11 10 5 4 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                      · exact Or.inr (fast10 92874376387105 0 1 5 10 11 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 4840437134625 0 1 3 10 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_2 G r2_10) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 98957777996065 0 1 5 4 11 7 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_0 G b0_10))
      · rcases e41 G with r4_11|b4_11
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 158699049464865 0 1 3 2 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_0 G r0_11))
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 74320238158080 2 3 10 11 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_2 G r2_9))
            · rcases e16 G with r1_8|b1_8
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 130038734794785 0 1 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 111364215874320 1 3 2 9 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_1 G r1_8))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 73699900596480 2 3 10 11 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e24 G with r2_8|b2_8
                        · rcases e1 G with r0_3|b0_3
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 105568270651425 0 1 8 5 4 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                            · exact Or.inr (fast10 130088523008545 0 1 5 4 9 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                          · exact Or.inr (fast10 130088120396065 0 1 5 4 9 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 11649649215265 0 1 5 4 6 7 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 176293646989345 0 1 5 4 9 8 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 b7_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 169614825029665 0 1 8 9 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e49 G with r6_9|b6_9
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167499530253345 0 1 3 2 9 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e52 G with r7_8|b7_8
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 167432404607760 1 3 2 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e32 G with r3_8|b3_8
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 74313542672640 2 3 10 11 5 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_2 G r2_9))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 3944798757120 2 3 10 4 5 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_2 G r2_9))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 315235971105 0 1 3 9 6 7 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_0 G r0_8))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 306646164240 1 3 2 9 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 132393524539425 0 1 3 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e23 G with r2_7|b2_7
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 131981492892705 0 1 3 2 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                    · rcases e28 G with r3_4|b3_4
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 516848366625 0 1 3 2 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 131981459338785 0 1 3 6 7 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 4988151543585 0 1 3 10 6 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_0 G r0_8))
                                            · rcases e24 G with r2_8|b2_8
                                              · rcases e35 G with r3_11|b3_11
                                                · rcases e16 G with r1_8|b1_8
                                                  · rcases e18 G with r1_10|b1_10
                                                    · exact Or.inl (fast9 3888673473825 0 1 10 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                                    · rcases e29 G with r3_5|b3_5
                                                      · rcases e57 G with r8_11|b8_11
                                                        · rcases e46 G with r5_10|b5_10
                                                          · exact Or.inl (fast9 6143820898560 2 3 4 5 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_2 G r2_9))
                                                          · rcases e1 G with r0_3|b0_3
                                                            · rcases e20 G with r2_4|b2_4
                                                              · exact Or.inl (fast9 590138848545 0 1 3 4 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                                              · rcases e38 G with r4_8|b4_8
                                                                · rcases e54 G with r7_10|b7_10
                                                                  · exact Or.inl (fast9 9180324836385 0 1 3 2 9 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                                  · rcases e42 G with r5_6|b5_6
                                                                    · exact Or.inl (fast9 40105423905 0 1 3 2 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
                                                                    · rcases e17 G with r1_9|b1_9
                                                                      · exact Or.inl (fast9 246222976545 0 1 9 6 7 2 3 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 r4_8 (r8_0 G r0_8))
                                                                      · exact Or.inr (fast10 167333911071265 0 1 9 4 5 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                                                · exact Or.inr (fast10 134576512172065 0 1 5 4 8 9 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                                                            · exact Or.inr (fast10 146237030639905 0 1 4 5 10 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                                        · exact Or.inr (fast10 134512087662625 0 1 5 4 9 8 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                                                      · exact Or.inr (fast10 134142721480225 0 1 4 5 3 2 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 134430486495265 0 1 8 9 4 5 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                                                · exact Or.inr (fast10 148435516037665 0 1 5 4 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 130331940424225 0 1 4 7 6 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 9180324836385 0 1 3 2 9 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 75868034079265 0 1 5 11 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e35 G with r3_11|b3_11
                                      · rcases e50 G with r6_10|b6_10
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 3751771391265 0 1 10 3 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                          · rcases e29 G with r3_5|b3_5
                                            · rcases e20 G with r2_4|b2_4
                                              · exact Or.inl (fast9 57206372901120 2 3 11 10 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                                              · rcases e57 G with r8_11|b8_11
                                                · exact Or.inl (fast9 148816422515745 0 1 3 2 9 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                · exact Or.inr (fast10 74103621356065 0 1 10 11 8 9 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 169326208579105 0 1 4 6 7 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 113595848591905 0 1 5 4 9 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 169326488618785 0 1 5 4 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169906020746785 0 1 4 6 7 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 111052691118625 0 1 5 4 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e54 G with r7_10|b7_10
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 4832769941760 2 3 7 10 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 306646164240 1 3 2 9 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4))
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 57828889862400 2 3 11 10 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_2 G r2_9))
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 7995238916880 1 3 2 9 8 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                                      · exact Or.inr (fast10 88623479809825 0 1 6 7 11 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 93020405393185 0 1 5 10 11 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 76529459003425 0 1 5 11 10 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 113912535580705 0 1 5 6 7 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 53293112269345 0 1 11 7 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · rcases e59 G with r9_11|b9_11
                · rcases e26 G with r2_10|b2_10
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 151140776812800 2 3 7 6 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                    · exact Or.inr (fast10 169833009774625 0 1 5 6 7 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 151004342651425 0 1 5 4 9 8 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (fast10 169906309169185 0 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e26 G with r2_10|b2_10
            · rcases e35 G with r3_11|b3_11
              · rcases e16 G with r1_8|b1_8
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 4842978293025 0 1 3 10 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_2 G r2_10) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 76381849400865 0 1 3 11 10 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                    · rcases e29 G with r3_5|b3_5
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 150785032024320 2 9 8 5 4 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167559563327265 0 1 3 5 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 76381707843105 0 1 3 11 10 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 57616995263760 1 3 11 10 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 95147282933520 1 3 7 6 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_1 G r1_8))
                                    · rcases e46 G with r5_10|b5_10
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 6150399931425 0 1 3 2 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 10047346663680 2 9 8 6 7 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_2 G r2_10))
                                          · rcases e24 G with r2_8|b2_8
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 167148122415360 2 3 7 6 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
                                              · exact Or.inr (fast10 123834798986785 0 1 5 4 3 2 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                                            · exact Or.inr (fast10 176431216936225 0 1 4 3 2 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                                      · rcases e24 G with r2_8|b2_8
                                        · rcases e6 G with r0_8|b0_8
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 57213267240225 0 1 11 10 2 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                                            · rcases e52 G with r7_8|b7_8
                                              · rcases e30 G with r3_6|b3_6
                                                · rcases e57 G with r8_11|b8_11
                                                  · rcases e28 G with r3_4|b3_4
                                                    · rcases e47 G with r5_11|b5_11
                                                      · exact Or.inl (fast9 111089336988705 0 1 3 2 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_0 G r0_8))
                                                      · rcases e42 G with r5_6|b5_6
                                                        · exact Or.inl (fast9 150664856674560 2 3 4 5 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_2 G r2_10))
                                                        · rcases e43 G with r5_7|b5_7
                                                          · exact Or.inl (fast9 150664605016320 2 3 4 5 7 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_2 G r2_10))
                                                          · rcases e23 G with r2_7|b2_7
                                                            · exact Or.inl (fast9 148474133755425 0 1 3 6 7 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                            · exact Or.inr (fast10 57658196757025 0 1 11 10 5 4 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 92360960154145 0 1 5 10 11 6 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 111633334730785 0 1 4 5 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 111052692101665 0 1 4 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 111641891110945 0 1 4 5 10 11 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 111714117025825 0 1 4 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 111639206758945 0 1 4 5 10 11 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 169760850706465 0 1 5 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 516842363425 0 1 5 4 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 169739376996865 0 2 3 5 4 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169760850575425 0 4 5 1 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 141083068897825 0 1 5 4 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 150978673510945 0 1 5 4 9 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
    · exact Or.inr (fast10 169687836393505 0 1 5 8 9 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
  · exact Or.inr (fast10 169696426197025 0 1 5 4 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_743 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (b7_11 : G.blue 7 11) (r3_10 : G.red 3 10) (b2_9 : G.blue 2 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e57 G with r8_11|b8_11
  · rcases e18 G with r1_10|b1_10
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 74103369265185 0 1 10 11 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
      · rcases e44 G with r5_8|b5_8
        · rcases e40 G with r4_10|b4_10
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 3807762481185 0 1 10 4 5 8 9 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_0 G r0_7))
            · rcases e26 G with r2_10|b2_10
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 10265818578960 1 6 7 3 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_1 G r1_10))
                · rcases e28 G with r3_4|b3_4
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 3951377667105 0 1 10 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e35 G with r3_11|b3_11
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 10265852125440 2 3 7 6 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_2 G r2_10))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 3740925514785 0 1 10 2 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 74101080748065 0 1 10 11 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 166061493592320 2 3 7 6 5 4 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) r8_11 (r11_2 G r2_11))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 10476270731520 2 6 7 3 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_2 G r2_10))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 161662576776225 0 1 10 2 3 4 5 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_8 r8_11 (r11_0 G r0_11))
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 167148121432320 2 3 7 6 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11))
                                        · rcases e20 G with r2_4|b2_4
                                          · rcases e11 G with r1_3|b1_3
                                            · exact Or.inl (fast9 150856436950800 1 3 9 8 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_1 G r1_10))
                                            · exact Or.inr (fast10 518234723905 0 4 5 1 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 176366795621665 0 1 5 4 2 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 132561568533025 0 1 5 4 6 7 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_0 G b0_2))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 3338926052385 0 1 10 2 3 7 6 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_0 G r0_8))
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 6636538643745 0 1 7 3 2 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                                        · rcases e51 G with r6_11|b6_11
                                          · exact Or.inl (fast9 144076406019105 0 1 10 2 3 7 6 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                          · rcases e39 G with r4_9|b4_9
                                            · exact Or.inl (fast9 3749515318305 0 1 10 2 3 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                                            · rcases e32 G with r3_8|b3_8
                                              · rcases e50 G with r6_10|b6_10
                                                · exact Or.inl (fast9 3338607747105 0 1 10 6 7 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                                                · exact Or.inr (fast10 132287831475745 0 1 5 4 9 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 106279053068065 0 1 5 4 6 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 141173867153185 0 1 5 4 8 9 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                  · rcases e48 G with r6_8|b6_8
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 6636538643745 0 1 7 3 2 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                                      · exact Or.inr (fast10 149122143553825 0 1 7 6 4 5 10 11 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) b2_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 92877211305505 0 1 5 10 11 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 123808425183265 0 1 5 4 6 7 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_2 G b2_11) b2_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 123834195020065 0 1 5 4 6 7 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e59 G with r9_11|b9_11
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 74051544440865 0 1 10 11 9 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) r3_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 518234854945 0 1 5 4 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 141221111813665 0 1 5 4 3 2 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 662017833025 0 7 6 1 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e39 G with r4_9|b4_9
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 74238516498465 0 1 10 11 8 5 4 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_0 G r0_3))
                  · exact Or.inr (fast10 131943093283105 0 1 5 4 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 148780254234145 0 1 5 4 9 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · rcases e49 G with r6_9|b6_9
            · rcases e11 G with r1_3|b1_3
              · rcases e52 G with r7_8|b7_8
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 443548250145 0 1 3 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 3815383253025 0 1 10 3 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 150655698673680 1 3 6 7 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 111355676401920 2 3 6 9 10 11 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 10476555935760 1 3 6 7 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_1 G r1_10))
                              · rcases e35 G with r3_11|b3_11
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 92868333023265 0 1 3 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 150651719020560 1 4 5 8 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_1 G r1_10))
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 148886198956065 0 1 3 7 6 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e26 G with r2_10|b2_10
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 9446327596065 0 1 3 2 6 7 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 10468567752960 2 3 4 5 8 7 6 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_10 (r10_2 G r2_10))
                                              · exact Or.inr (fast10 76528566564865 0 6 7 11 10 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 113912532109345 0 1 4 6 7 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 93022129948705 0 1 4 10 11 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_0 G b0_8))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 148886198956065 0 1 3 7 6 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 106215886845985 0 1 5 4 7 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 132561568533025 0 1 5 4 6 7 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_0 G b0_2))
                      · exact Or.inr (fast10 111052691118625 0 1 5 4 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 111705391893025 0 1 5 4 10 11 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · exact Or.inr (fast10 148436659089985 0 2 3 1 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 111671166372385 0 1 5 4 10 11 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_0 G b0_2))
        · rcases e40 G with r4_10|b4_10
          · rcases e19 G with r1_11|b1_11
            · rcases e8 G with r0_10|b0_10
              · rcases e26 G with r2_10|b2_10
                · rcases e35 G with r3_11|b3_11
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 62673613504545 0 1 11 3 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_0 G r0_10))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 60842516693025 0 1 11 3 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 63189001715745 0 1 11 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 63187565494305 0 1 11 3 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 151076598730785 0 1 6 7 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 63032948908065 0 1 11 8 9 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 95211966433825 0 1 6 7 11 10 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e9 G with r0_11|b0_11
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 165442945565985 0 1 7 3 2 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 132561568533025 0 1 5 4 6 7 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_0 G b0_2))
                              · exact Or.inr (fast10 176405450348065 0 1 5 4 3 2 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 589293774625 0 1 7 6 4 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                  · exact Or.inr (fast10 141100852475425 0 1 5 8 9 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 148797433841185 0 1 5 8 9 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 169550399537665 0 2 9 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 53430558525985 0 1 11 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
          · exact Or.inr (fast10 148659997377025 0 2 9 8 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · rcases e45 G with r5_9|b5_9
      · rcases e38 G with r4_8|b4_8
        · rcases e48 G with r6_8|b6_8
          · rcases e58 G with r9_10|b9_10
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 113821810172160 2 3 7 6 8 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_2 G r2_5))
              · rcases e1 G with r0_3|b0_3
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 371636539425 0 1 4 5 9 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57745843064865 0 1 11 10 8 4 5 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_0 G r0_3))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 427472228385 0 1 8 4 5 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 495339528225 0 1 8 6 7 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 74149768333345 0 1 10 11 7 6 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_2 G b2_9) b2_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 169541809603600 1 8 9 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 73668730792225 0 1 10 11 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 132561568533025 0 1 5 4 6 7 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_0 G b0_2))
          · rcases e41 G with r4_11|b4_11
            · rcases e1 G with r0_3|b0_3
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 113903124418560 3 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                · rcases e29 G with r3_5|b3_5
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 76375660892160 3 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 129968262942720 3 5 9 8 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 132173328125985 0 1 9 5 4 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 62015038328865 0 1 11 4 5 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 151075480150785 0 3 2 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e52 G with r7_8|b7_8
                                  · rcases e21 G with r2_5|b2_5
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 9094177562880 2 3 5 9 8 7 6 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_2 G r2_4))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 111083041071360 2 3 5 4 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
                                        · rcases e28 G with r3_4|b3_4
                                          · rcases e11 G with r1_3|b1_3
                                            · rcases e14 G with r1_6|b1_6
                                              · exact Or.inl (fast9 22606682145 0 1 6 7 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                              · rcases e4 G with r0_6|b0_6
                                                · exact Or.inl (fast9 6629433357345 0 1 3 2 4 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                                · rcases e9 G with r0_11|b0_11
                                                  · exact Or.inl (fast9 158845077107745 0 1 3 2 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                  · rcases e37 G with r4_7|b4_7
                                                    · exact Or.inl (fast9 111631310004480 2 3 7 4 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                                                    · exact Or.inr (fast10 169550367096865 0 1 9 8 6 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 169696422802465 0 1 3 2 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 169327059031585 0 1 5 4 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169696425935905 0 1 5 2 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169769407086625 0 1 5 4 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169696425083920 1 5 4 2 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 111671166372385 0 1 5 4 10 11 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_0 G b0_2))
                  · exact Or.inr (fast10 73668730788385 0 1 10 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 74248542529825 0 1 10 11 7 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 88615496714785 0 1 5 4 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
        · exact Or.inr (fast10 74321557391905 0 1 10 11 7 6 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
      · exact Or.inr (fast10 74287206042145 0 1 10 11 7 6 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_0 G b0_2))
  · exact Or.inr (fast10 123799835249185 0 1 5 4 6 7 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))

theorem b910_744 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b3_9 : G.blue 3 9) (_r7_8 : G.red 7 8) (r6_11 : G.red 6 11) (r9_11 : G.red 9 11) (r4_8 : G.red 4 8) (b2_5 : G.blue 2 5) (r7_10 : G.red 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e3 G with r0_5|b0_5
  · rcases e10 G with r1_2|b1_2
    · exact Or.inl (fast9 6628486693665 0 1 2 3 7 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
    · rcases e1 G with r0_3|b0_3
      · exact Or.inl (fast9 88404194238465 0 3 7 6 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
      · rcases e15 G with r1_7|b1_7
        · exact Or.inl (fast9 88404194230305 0 1 7 6 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
        · rcases e44 G with r5_8|b5_8
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 106069679419425 0 1 3 7 6 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 88404193255680 2 3 7 6 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 115811765387265 0 5 4 8 9 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 59405111918625 0 1 11 6 7 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                  · exact Or.inr (fast10 169326774920065 0 3 2 5 4 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · rcases e10 G with r1_2|b1_2
    · rcases e12 G with r1_4|b1_4
      · exact Or.inl (fast9 106069670572560 1 2 3 7 6 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_1 G r1_4))
      · rcases e6 G with r0_8|b0_8
        · exact Or.inl (fast9 123735155688225 0 1 2 3 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
        · rcases e23 G with r2_7|b2_7
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 106069670560545 0 1 2 7 6 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 123581647560960 2 3 5 4 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 115965274632720 1 2 3 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_1 G r1_10))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 165507906945825 0 1 2 3 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 186032220226945 0 8 9 3 2 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 663122904865 0 1 5 4 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e50 G with r6_10|b6_10
      · rcases e29 G with r3_5|b3_5
        · exact Or.inl (fast9 113613027348480 3 5 4 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7))
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (fast9 111566943494400 2 3 7 6 10 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
          · rcases e5 G with r0_7|b0_7
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 113613025247265 0 1 4 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
              · rcases e6 G with r0_8|b0_8
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 130331940237345 0 1 3 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 3888354715425 0 1 10 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 73707628296225 0 1 10 11 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_0 G r0_8))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 108891471347745 0 1 10 7 6 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_0 G r0_8))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 127033690570785 0 1 10 3 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 95146414930465 0 1 4 5 11 10 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                          · exact Or.inr (fast10 435816051745 0 1 3 2 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · rcases e55 G with r7_11|b7_11
                      · rcases e57 G with r8_11|b8_11
                        · rcases e25 G with r2_9|b2_9
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 141258303493665 0 1 6 7 3 2 9 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 r9_11 (r11_8 G r8_11) (r8_0 G r0_8))
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 9042634232865 0 1 9 2 3 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 88614644424960 2 3 7 6 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150849569444865 0 8 9 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 132393172223265 0 1 7 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 169325671839265 0 1 7 6 4 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 92398545272865 0 1 7 10 11 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 111090209390625 0 1 7 6 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_0 G r0_8))
                                · rcases e48 G with r6_8|b6_8
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 148473630442785 0 1 7 3 2 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                      · rcases e16 G with r1_8|b1_8
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 94597534973985 0 1 7 6 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_0 G r0_8))
                                          · rcases e45 G with r5_9|b5_9
                                            · exact Or.inl (fast9 88412782067745 0 1 7 6 11 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                                            · rcases e26 G with r2_10|b2_10
                                              · exact Or.inl (fast9 129781966325025 0 1 7 3 2 10 11 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_0 G r0_8))
                                              · rcases e23 G with r2_7|b2_7
                                                · rcases e1 G with r0_3|b0_3
                                                  · exact Or.inl (fast9 111065505503265 0 1 8 6 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                                  · rcases e43 G with r5_7|b5_7
                                                    · rcases e49 G with r6_9|b6_9
                                                      · rcases e2 G with r0_4|b0_4
                                                        · exact Or.inl (fast9 113628527788065 0 1 7 6 9 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_0 G r0_4))
                                                        · rcases e32 G with r3_8|b3_8
                                                          · rcases e27 G with r2_11|b2_11
                                                            · exact Or.inl (fast9 95147333256225 0 1 7 2 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                                            · rcases e24 G with r2_8|b2_8
                                                              · rcases e34 G with r3_10|b3_10
                                                                · exact Or.inl (fast9 7186403054625 0 1 7 2 3 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                                                · rcases e4 G with r0_6|b0_6
                                                                  · exact Or.inl (fast9 141245250819105 0 1 7 2 3 8 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                                                  · exact Or.inr (fast10 74148492174625 0 1 10 11 2 3 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                                                              · exact Or.inr (fast10 148730432599585 0 1 3 9 8 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                          · exact Or.inr (fast10 148794857109025 0 1 3 8 9 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                      · exact Or.inr (fast10 74217157994785 0 1 10 11 5 4 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                                    · exact Or.inr (fast10 131942811150625 0 1 4 6 7 5 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                                · rcases e1 G with r0_3|b0_3
                                                  · exact Or.inl (fast9 94848027758625 0 1 8 9 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                                  · exact Or.inr (fast10 73669549664545 0 1 10 11 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 169539648570640 1 8 9 3 2 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                                    · exact Or.inr (fast10 74288024914465 0 1 10 11 5 4 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 74320237169185 0 1 10 11 5 4 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 111090209399040 2 3 7 6 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_2 G r2_8))
                                · exact Or.inr (fast10 589289585185 0 1 7 6 4 5 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e8 G with r0_10|b0_10
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 151067539026945 0 7 3 2 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 74217157990945 0 1 10 11 5 4 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 169325671839265 0 1 7 6 4 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 589289585185 0 1 7 6 4 5 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                · exact Or.inr (fast10 434675218465 0 1 7 6 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 74101081864225 0 1 10 11 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 73668732885025 0 1 10 11 7 6 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 (b5_0 G b0_5))
                · rcases e43 G with r5_7|b5_7
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74039071014945 0 1 10 11 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e41 G with r4_11|b4_11
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 105778870847265 0 1 9 8 4 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 149079124680960 2 3 7 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e15 G with r1_7|b1_7
                                · rcases e9 G with r0_11|b0_11
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 97201820808225 0 1 3 2 11 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 106206757078305 0 1 7 3 2 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 163853883605025 0 1 7 6 10 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 74328709695265 0 1 10 11 5 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 186032220230785 0 8 9 2 3 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 662304032545 0 1 7 6 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 73668732885025 0 1 10 11 7 6 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 (b5_0 G b0_5))
                        · exact Or.inr (fast10 74328710678305 0 1 10 11 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 74328711791905 0 1 10 11 2 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 662840772385 0 1 4 6 7 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e24 G with r2_8|b2_8
              · rcases e16 G with r1_8|b1_8
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150647705981985 0 1 8 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 94848027758625 0 1 8 9 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 57214953879585 0 1 11 10 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 662017705825 0 7 6 4 5 1 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 169325383411585 0 7 6 4 5 3 2 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 290606044705 0 1 8 9 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 363620492065 0 1 2 8 9 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e57 G with r8_11|b8_11
        · rcases e6 G with r0_8|b0_8
          · rcases e19 G with r1_11|b1_11
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 52816630013985 0 1 11 6 7 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_8 (r8_0 G r0_8))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 52816622675745 0 1 11 6 7 3 2 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 r4_8 (r8_0 G r0_8))
                · rcases e53 G with r7_9|b7_9
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 61612715173665 0 1 11 6 7 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 92398545272865 0 1 7 10 11 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 132393172223265 0 1 7 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 94597534973985 0 1 7 6 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_0 G r0_8))
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 88412782067745 0 1 7 6 11 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                              · rcases e17 G with r1_9|b1_9
                                · rcases e9 G with r0_11|b0_11
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 123734618817825 0 1 7 3 2 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 167363064387105 0 1 9 7 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 167363070001185 0 1 9 7 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 132187282232865 0 1 9 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                          · rcases e16 G with r1_8|b1_8
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 158555026317345 0 1 9 8 4 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                              · exact Or.inr (fast10 186034233360640 2 8 9 3 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_9 G) (b9_3 G b3_9) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                                            · exact Or.inr (fast10 113537605764385 0 1 8 9 2 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 186161203462945 0 1 2 3 9 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 115964922316065 0 1 7 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · rcases e55 G with r7_11|b7_11
                                      · rcases e48 G with r6_8|b6_8
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 52816831337505 0 1 11 2 3 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_0 G r0_8))
                                          · exact Or.inr (fast10 11203580937505 0 1 9 3 2 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                                        · exact Or.inr (fast10 11364610884385 0 1 2 3 9 8 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169327061254945 0 1 2 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 113456001402145 0 1 9 3 2 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e41 G with r4_11|b4_11
                          · rcases e58 G with r9_10|b9_10
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 53220358029345 0 1 11 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                              · rcases e35 G with r3_11|b3_11
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 52816663560225 0 1 11 3 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 53366948381985 0 1 11 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 57558467377185 0 1 11 10 9 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_0 G r0_8))
                                      · exact Or.inr (fast10 507688682785 0 1 7 6 2 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 150633972070945 0 1 7 6 4 5 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                            · exact Or.inr (fast10 5910758520865 0 1 7 6 10 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 113250580928545 0 1 7 6 4 11 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_0 G b0_5))
                        · exact Or.inr (fast10 589293778465 0 1 7 6 4 2 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e47 G with r5_11|b5_11
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 62707931834145 0 1 11 6 7 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 11478454527265 0 1 5 4 2 3 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 167471103361825 0 1 2 3 9 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                    · rcases e11 G with r1_3|b1_3
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 105592936476705 0 1 3 7 6 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 167471103361825 0 1 2 3 9 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                      · exact Or.inr (fast10 435816051745 0 1 3 2 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · rcases e45 G with r5_9|b5_9
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 88468617765120 2 3 7 6 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                · rcases e53 G with r7_9|b7_9
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 141121472888865 0 1 4 5 9 7 6 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_8 G r8_11) (r8_0 G r0_8))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 132240267939840 3 4 5 9 8 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7))
                        · rcases e43 G with r5_7|b5_7
                          · rcases e5 G with r0_7|b0_7
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 73707636129825 0 1 10 11 6 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_0 G r0_8))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 150659790086400 2 3 7 5 4 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_2 G r2_10))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 123573059715105 0 1 8 4 5 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 7984489518625 0 1 8 9 3 2 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 131944236200545 0 2 3 4 5 1 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 57176307046945 0 1 11 10 6 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 57681505192225 0 1 11 10 6 8 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_0 G b0_5))
                  · exact Or.inr (fast10 57657346001185 0 1 11 10 6 7 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_0 G b0_5))
              · exact Or.inr (fast10 57724452117025 0 1 11 10 6 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e27 G with r2_11|b2_11
            · rcases e15 G with r1_7|b1_7
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 164950235685120 2 3 5 4 8 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_2 G r2_11))
                · rcases e9 G with r0_11|b0_11
                  · rcases e58 G with r9_10|b9_10
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 158910373036065 0 1 7 6 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 165507370075425 0 1 7 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 7258582058785 0 1 5 4 6 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 9457641079585 0 1 2 3 5 4 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 186032354444545 0 8 9 3 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 662304032545 0 1 7 6 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 111712168806145 0 5 4 6 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 113546195710465 0 2 3 9 8 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_745 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b3_9 : G.blue 3 9) (r7_8 : G.red 7 8) (r6_11 : G.red 6 11) (r9_11 : G.red 9 11) (r4_8 : G.red 4 8) (b2_5 : G.blue 2 5) (b7_10 : G.blue 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e58 G with r9_10|b9_10
    · rcases e10 G with r1_2|b1_2
      · exact Or.inl (fast9 167633915757345 0 1 2 3 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e35 G with r3_11|b3_11
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (fast9 95074269077760 2 3 7 6 11 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 167633165291520 3 7 6 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11))
            · rcases e16 G with r1_8|b1_8
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 158344578097185 0 1 8 4 5 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                · rcases e8 G with r0_10|b0_10
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 167620762424865 0 1 8 7 3 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e19 G with r1_11|b1_11
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 115462763477025 0 1 8 7 6 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 150647594053665 0 1 8 4 5 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 63253426225185 0 1 11 3 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 63253594002465 0 1 11 2 3 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_7 r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 186043042504960 2 3 9 8 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_2 G b2_11))
                        · exact Or.inr (fast10 57176056371745 0 1 11 10 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 130396619541025 0 1 5 6 7 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e49 G with r6_9|b6_9
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 132187617779745 0 1 9 6 7 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · exact Or.inr (fast10 11212422530305 0 8 9 3 2 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 11478706185505 0 1 5 4 2 3 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 11203832595745 0 1 9 3 2 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_0 G b0_10))
              · rcases e18 G with r1_10|b1_10
                · rcases e5 G with r0_7|b0_7
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 109214844356385 0 1 10 8 9 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                    · exact Or.inr (fast10 111713225574160 1 5 6 7 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                  · exact Or.inr (fast10 290607027745 0 1 8 9 3 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 11212422530320 1 8 9 3 2 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_1 G b1_10))
        · exact Or.inr (fast10 148435767695905 0 1 5 4 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 8248035154465 0 1 5 4 6 7 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · rcases e11 G with r1_3|b1_3
    · rcases e7 G with r0_9|b0_9
      · exact Or.inl (fast9 113903690330145 0 1 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
      · exact Or.inr (fast10 185957174621185 0 9 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 185819735667745 0 1 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_746 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b3_9 : G.blue 3 9) (r7_8 : G.red 7 8) (r6_11 : G.red 6 11) (r9_11 : G.red 9 11) (b4_8 : G.blue 4 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e43 G with r5_7|b5_7
  · rcases e18 G with r1_10|b1_10
    · rcases e2 G with r0_4|b0_4
      · exact Or.inl (fast9 74038534275105 0 1 10 11 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
      · rcases e10 G with r1_2|b1_2
        · exact Or.inl (fast9 115965274632720 1 2 3 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_1 G r1_10))
        · rcases e5 G with r0_7|b0_7
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 109214844356385 0 1 10 8 9 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
            · rcases e46 G with r5_10|b5_10
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 111568490790945 0 1 4 5 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                · rcases e34 G with r3_10|b3_10
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 113611289207040 2 3 7 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 126858708713505 0 1 10 5 4 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_9 r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 3743466669345 0 1 10 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 151141060055040 3 4 5 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 127033690570785 0 1 10 3 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 74039187996705 0 1 10 11 9 8 6 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) r5_7 (r7_0 G r0_7))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e37 G with r4_7|b4_7
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 59672396593185 0 1 11 9 8 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
                                        · rcases e55 G with r7_11|b7_11
                                          · rcases e50 G with r6_10|b6_10
                                            · rcases e53 G with r7_9|b7_9
                                              · rcases e21 G with r2_5|b2_5
                                                · exact Or.inl (fast9 132376068890880 2 3 7 6 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                                                · rcases e15 G with r1_7|b1_7
                                                  · rcases e8 G with r0_10|b0_10
                                                    · rcases e24 G with r2_8|b2_8
                                                      · exact Or.inl (fast9 150659785573665 0 1 7 3 2 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                      · rcases e3 G with r0_5|b0_5
                                                        · exact Or.inl (fast9 132376068882465 0 1 7 6 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                                        · rcases e26 G with r2_10|b2_10
                                                          · rcases e1 G with r0_3|b0_3
                                                            · exact Or.inl (fast9 132376059482145 0 1 7 6 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                                            · rcases e11 G with r1_3|b1_3
                                                              · exact Or.inl (fast9 150660322440225 0 1 3 2 7 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                              · rcases e40 G with r4_10|b4_10
                                                                · rcases e58 G with r9_10|b9_10
                                                                  · rcases e29 G with r3_5|b3_5
                                                                    · exact Or.inl (fast9 10476871491840 2 3 5 4 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_2 G r2_10))
                                                                    · rcases e32 G with r3_8|b3_8
                                                                      · exact Or.inl (fast9 150659785577505 0 1 7 2 3 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                                      · rcases e4 G with r0_6|b0_6
                                                                        · exact Or.inl (fast9 7113422165025 0 1 7 2 3 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                                                        · exact Or.inr (fast10 53283542029345 0 1 11 2 3 8 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_0 G b0_6))
                                                                  · exact Or.inr (fast10 95073407153185 0 1 3 2 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                                                · exact Or.inr (fast10 132237759165985 0 1 3 9 8 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_2 G b2_8) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                                          · exact Or.inr (fast10 57690011821345 0 1 11 10 2 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                                    · exact Or.inr (fast10 169758585813025 0 1 5 4 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 662304032545 0 1 7 6 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 663696524065 0 1 2 3 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 76527835808545 0 1 2 11 10 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 71031619846945 0 1 2 11 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 662837823265 0 1 5 6 7 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 662589375265 0 1 2 7 6 5 4 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 76529455858465 0 1 2 11 10 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e54 G with r7_10|b7_10
                          · rcases e9 G with r0_11|b0_11
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 161655992370465 0 1 10 3 2 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 126858704209185 0 1 10 3 2 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_9 r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 162209645002785 0 1 10 5 4 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_7 r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 581266872865 0 1 5 4 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 176428753914145 0 1 5 4 6 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 76520866054945 0 1 2 11 10 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                  · exact Or.inr (fast10 167559562557985 0 1 5 4 8 9 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
              · exact Or.inr (fast10 92947391084065 0 1 5 10 11 2 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
          · rcases e44 G with r5_8|b5_8
            · rcases e34 G with r3_10|b3_10
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 88404193255680 2 3 7 6 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                · rcases e48 G with r6_8|b6_8
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 109214702772480 2 3 10 8 9 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5))
                    · exact Or.inr (fast10 445220672545 0 1 5 2 3 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 518234858785 0 1 5 4 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
              · rcases e9 G with r0_11|b0_11
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 161926581583905 0 1 10 9 8 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 5942775661345 0 1 2 3 10 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 185818057836385 0 7 6 4 5 1 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 372210418465 0 1 2 3 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
    · rcases e9 G with r0_11|b0_11
      · rcases e47 G with r5_11|b5_11
        · rcases e10 G with r1_2|b1_2
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 158911111103265 0 1 2 4 5 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_7 r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 165507906945825 0 1 2 3 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
              · exact Or.inr (fast10 3879513528865 0 1 10 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e54 G with r7_10|b7_10
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 165507911319585 0 1 4 5 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 127977954812160 2 3 7 10 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                · rcases e50 G with r6_10|b6_10
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 165507725656065 0 4 5 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 167568958890240 2 3 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 165507911328000 2 3 4 5 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11))
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 164052558938145 0 1 9 8 10 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 165507722391585 0 1 3 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 165507374588160 2 3 7 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11))
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 146742734496000 2 3 7 6 10 8 9 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_5 G r5_11) (r5_2 G r2_5))
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e5 G with r0_7|b0_7
                                          · rcases e25 G with r2_9|b2_9
                                            · exact Or.inl (fast9 111704389198080 2 3 7 6 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_2 G r2_9))
                                            · rcases e15 G with r1_7|b1_7
                                              · rcases e1 G with r0_3|b0_3
                                                · exact Or.inl (fast9 123579903547425 0 1 7 5 8 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                                · rcases e7 G with r0_9|b0_9
                                                  · exact Or.inl (fast9 106206763959585 0 1 7 3 2 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                                                  · rcases e41 G with r4_11|b4_11
                                                    · exact Or.inl (fast9 163853882621985 0 1 7 6 10 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                    · rcases e32 G with r3_8|b3_8
                                                      · exact Or.inl (fast9 163853874788385 0 1 7 6 10 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                                                      · exact Or.inr (fast10 74393135187745 0 1 10 11 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                              · rcases e3 G with r0_5|b0_5
                                                · rcases e14 G with r1_6|b1_6
                                                  · exact Or.inl (fast9 123180795581985 0 1 6 7 3 2 11 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_5 G r5_8) (r5_0 G r0_5))
                                                  · rcases e30 G with r3_6|b3_6
                                                    · exact Or.inl (fast9 88251245295105 0 5 8 9 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                                    · exact Or.inr (fast10 443264031265 0 1 7 6 3 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                                · exact Or.inr (fast10 507689404705 0 1 7 6 4 8 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_0 G b0_5))
                                          · exact Or.inr (fast10 445220672545 0 1 5 2 3 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 113546060380705 0 1 3 9 8 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                  · rcases e15 G with r1_7|b1_7
                                    · rcases e41 G with r4_11|b4_11
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 167568954377505 0 1 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e5 G with r0_7|b0_7
                                          · rcases e45 G with r5_9|b5_9
                                            · exact Or.inl (fast9 164334919483425 0 1 7 6 10 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                                            · rcases e57 G with r8_11|b8_11
                                              · rcases e7 G with r0_9|b0_9
                                                · exact Or.inl (fast9 113903338013985 0 1 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                · rcases e35 G with r3_11|b3_11
                                                  · rcases e23 G with r2_7|b2_7
                                                    · rcases e16 G with r1_8|b1_8
                                                      · exact Or.inl (fast9 162742300346145 0 1 8 10 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                                                      · rcases e53 G with r7_9|b7_9
                                                        · rcases e40 G with r4_10|b4_10
                                                          · exact Or.inl (fast9 165507374579745 0 1 7 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                                          · rcases e1 G with r0_3|b0_3
                                                            · exact Or.inl (fast9 146742725087265 0 1 7 6 10 8 9 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                                            · rcases e19 G with r1_11|b1_11
                                                              · rcases e37 G with r4_7|b4_7
                                                                · rcases e21 G with r2_5|b2_5
                                                                  · exact Or.inl (fast9 146742734496000 2 3 7 6 10 8 9 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_5 G r5_11) (r5_2 G r2_5))
                                                                  · rcases e29 G with r3_5|b3_5
                                                                    · exact Or.inl (fast9 166062061789440 2 3 5 4 7 6 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) r8_11 (r11_2 G r2_11))
                                                                    · rcases e3 G with r0_5|b0_5
                                                                      · exact Or.inl (fast9 146742734487585 0 1 7 6 10 8 9 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                                                      · rcases e46 G with r5_10|b5_10
                                                                        · exact Or.inl (fast9 165507375562785 0 1 7 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                        · rcases e48 G with r6_8|b6_8
                                                                          · rcases e22 G with r2_6|b2_6
                                                                            · exact Or.inl (fast9 158910400972065 0 1 7 3 2 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                            · rcases e4 G with r0_6|b0_6
                                                                              · exact Or.inl (fast9 106069468664865 0 1 7 2 3 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                                                              · exact Or.inr (fast10 3805514336545 0 1 10 4 5 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_0 G b0_6))
                                                                          · exact Or.inr (fast10 3878460696865 0 1 10 5 4 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                                                · rcases e22 G with r2_6|b2_6
                                                                  · rcases e4 G with r0_6|b0_6
                                                                    · exact Or.inl (fast9 105554077120545 0 1 7 5 4 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
                                                                    · exact Or.inr (fast10 371958760225 0 1 2 3 9 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                                                  · exact Or.inr (fast10 654252090145 0 1 2 6 7 4 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                                              · exact Or.inr (fast10 57754431891745 0 1 11 10 4 5 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                                        · exact Or.inr (fast10 362509015585 0 1 5 8 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 727301174305 0 1 3 2 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 74393137403425 0 1 10 11 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 74238517484065 0 1 10 11 8 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 372210418465 0 1 2 3 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 74247106304545 0 1 10 11 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 74218478213665 0 1 10 11 7 6 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 113613028331520 3 4 5 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 148804318798080 2 3 7 6 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 158773222060065 0 1 3 7 6 9 8 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_0 G r0_11))
                                  · rcases e8 G with r0_10|b0_10
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 167560486060065 0 1 7 5 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 169759169869840 1 7 6 4 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                                    · exact Or.inr (fast10 169621151168545 0 1 3 9 8 4 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 74328710808865 0 1 10 11 2 5 4 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e37 G with r4_7|b4_7
                                · rcases e15 G with r1_7|b1_7
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 151140709957665 0 1 7 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 169737194862625 0 1 5 4 6 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169759169869840 1 7 6 4 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                                · exact Or.inr (fast10 74150866216225 0 1 10 11 2 3 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                              · exact Or.inr (fast10 158765734431265 0 1 5 4 8 9 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_0 G b0_2))
                        · exact Or.inr (fast10 74182685254945 0 1 10 11 2 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e44 G with r5_8|b5_8
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 113903426085120 2 3 7 5 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) r5_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 158910843466785 0 1 3 2 7 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 106071016546560 2 3 4 5 6 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 r6_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7))
                              · rcases e35 G with r3_11|b3_11
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 158554997686305 0 1 9 8 5 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_0 G r0_11))
                                  · rcases e37 G with r4_7|b4_7
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 151140709966080 2 3 7 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                                      · rcases e15 G with r1_7|b1_7
                                        · rcases e7 G with r0_9|b0_9
                                          · exact Or.inl (fast9 106206763963425 0 1 7 2 3 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e48 G with r6_8|b6_8
                                            · exact Or.inl (fast9 158910406459425 0 1 7 4 5 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                            · exact Or.inr (fast10 8422568515105 0 1 5 4 3 2 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_6 G b6_10) b6_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 9159707944720 1 5 4 8 9 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                                    · exact Or.inr (fast10 3879765187105 0 1 10 6 7 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 113903426076705 0 1 7 5 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 132231993648400 1 4 8 9 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                                  · exact Or.inr (fast10 95283967443745 0 1 2 3 11 10 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 11358194329360 1 5 4 8 9 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_1 G b1_10))
                      · exact Or.inr (fast10 3878429235745 0 1 10 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 3878428252705 0 1 10 6 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 3879513528865 0 1 10 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 74247105321505 0 1 10 11 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 186113825583745 0 2 3 9 8 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 580981791265 0 1 5 7 6 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
end WildCycles.Offset
