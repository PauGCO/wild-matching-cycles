import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_560 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (r0_7 : G.red 0 7) (b4_8 : G.blue 4 8) (r9_11 : G.red 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e15 G with r1_7|b1_7
    · rcases e34 G with r3_10|b3_10
      · exact Or.inl (fast9 76075010909985 0 1 9 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
      · rcases e19 G with r1_11|b1_11
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 53075467763745 0 1 11 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e7 G with r0_9|b0_9
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 149053424074785 0 1 7 6 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
              · rcases e16 G with r1_8|b1_8
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 94848313393185 0 1 8 9 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 53075461039905 0 1 11 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e13 G with r1_5|b1_5
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 149052632335905 0 1 5 4 6 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 141356050970145 0 1 5 4 6 2 3 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_0 G r0_9))
                            · rcases e25 G with r2_9|b2_9
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 290313430305 0 1 8 9 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 151114216637985 0 1 5 4 6 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 149054242947105 0 1 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                        · rcases e31 G with r3_7|b3_7
                                          · exact Or.inl (fast9 620173228065 0 1 5 4 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                                          · rcases e18 G with r1_10|b1_10
                                            · exact Or.inl (fast9 149053137748065 0 7 6 4 5 1 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                            · rcases e52 G with r7_8|b7_8
                                              · exact Or.inl (fast9 517899290145 0 1 5 4 6 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                              · exact Or.inr (fast10 73694399928865 0 1 10 11 7 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 169760847573505 0 2 3 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 148462428762625 0 2 3 4 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 149053137748065 0 7 6 4 5 1 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 74320120863265 0 1 10 11 3 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                · exact Or.inr (fast10 148462427779585 0 2 3 5 4 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e30 G with r3_6|b3_6
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 111568536732705 0 1 6 2 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 106070978614305 0 1 6 2 3 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                · rcases e25 G with r2_9|b2_9
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 517867963425 0 1 6 2 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 106070984097825 0 1 6 4 5 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                        · rcases e4 G with r0_6|b0_6
                                          · rcases e8 G with r0_10|b0_10
                                            · exact Or.inl (fast9 151115001779745 0 1 7 6 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e49 G with r6_9|b6_9
                                              · rcases e28 G with r3_4|b3_4
                                                · exact Or.inl (fast9 517862741025 0 1 6 2 3 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                                · rcases e42 G with r5_6|b5_6
                                                  · rcases e54 G with r7_10|b7_10
                                                    · exact Or.inl (fast9 132356178461985 0 1 6 3 2 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                                    · rcases e31 G with r3_7|b3_7
                                                      · exact Or.inl (fast9 414787667745 0 1 6 5 4 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                                                      · exact Or.inr (fast10 129765997845025 0 1 5 4 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 113251110656545 0 1 5 6 7 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 169760850460705 0 1 5 3 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 148462426412065 0 1 5 2 3 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 151002463631905 0 1 5 4 9 8 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 111703512873505 0 1 5 4 10 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                            · exact Or.inr (fast10 111052691118625 0 1 5 4 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 131964484229665 0 1 5 4 8 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 94559132949025 0 1 6 7 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · rcases e43 G with r5_7|b5_7
                  · rcases e30 G with r3_6|b3_6
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 149053417477665 0 1 7 6 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 53075436306465 0 1 11 9 8 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                        · exact Or.inr (fast10 113264000277025 0 1 8 6 7 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 111065576806945 0 1 8 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 131955896392225 0 1 8 4 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · rcases e43 G with r5_7|b5_7
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 53075436306465 0 1 11 9 8 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                · rcases e2 G with r0_4|b0_4
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 76075017633825 0 1 9 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 111778541351425 0 2 3 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 92395074630145 0 2 3 10 11 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 93086444696065 0 2 3 10 11 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e43 G with r5_7|b5_7
          · rcases e48 G with r6_8|b6_8
            · rcases e25 G with r2_9|b2_9
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 653492770320 1 7 5 4 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e45 G with r5_9|b5_9
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 370294167585 0 1 7 5 9 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151115008376865 0 1 7 6 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 74013433331745 0 1 10 11 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 509314348065 0 1 3 2 6 8 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_0 G r0_7))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 130293088714785 0 1 7 5 4 10 11 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_0 G r0_6))
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 208683881505 0 1 9 2 3 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                  · rcases e21 G with r2_5|b2_5
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 290319697185 0 1 8 9 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 169339946033185 0 1 8 4 5 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 113251116923425 0 1 3 6 7 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                              · exact Or.inr (fast10 148462427779105 0 1 3 5 4 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 74184118607905 0 1 10 11 7 6 9 8 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_0 G b0_3))
                  · exact Or.inr (fast10 57608404245025 0 1 11 10 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 57827446446625 0 1 11 10 3 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
            · exact Or.inr (fast10 52803494451745 0 1 11 7 6 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · rcases e33 G with r3_9|b3_9
            · rcases e16 G with r1_8|b1_8
              · rcases e39 G with r4_9|b4_9
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 290319566625 0 1 8 9 4 5 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e4 G with r0_6|b0_6
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 111338588239905 0 1 8 9 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 5787877834785 0 1 8 9 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 111338596073505 0 1 8 9 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 290279753505 0 1 8 9 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                              · exact Or.inr (fast10 57198234737185 0 1 11 10 8 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 148462427779585 0 2 3 5 4 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 57543980718625 0 1 11 10 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 57608405228065 0 1 11 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 131955896392225 0 1 8 4 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 53357458135585 0 1 11 7 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 75892886313505 0 1 7 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
  · rcases e13 G with r1_5|b1_5
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 151114722050145 0 7 6 4 5 1 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_9 r9_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e6 G with r0_8|b0_8
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 123734305538145 0 7 6 4 5 1 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
          · rcases e40 G with r4_10|b4_10
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 130331655340065 0 1 7 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (fast10 11034651288865 0 1 7 6 2 3 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 63772841047585 0 1 11 7 6 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 169335649949185 0 8 4 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 129766148803105 0 1 5 4 8 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))

theorem b910_561 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (r0_7 : G.red 0 7) (b4_8 : G.blue 4 8) (b9_11 : G.blue 9 11) (r0_6 : G.red 0 6) (_r1_7 : G.red 1 7) (r1_10 : G.red 1 10) (r2_6 : G.red 2 6) (r5_8 : G.red 5 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · exact Or.inl (fast9 223494961185 0 1 9 8 5 4 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_0 G r0_6))
  · rcases e14 G with r1_6|b1_6
    · rcases e33 G with r3_9|b3_9
      · rcases e47 G with r5_11|b5_11
        · exact Or.inl (fast9 151002501104400 1 6 2 3 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_1 G r1_10))
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 3732481800225 0 1 10 5 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_0 G r0_6))
          · rcases e16 G with r1_8|b1_8
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 225877297185 0 1 9 8 5 4 6 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6) r2_7 (r7_0 G r0_7))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 433947113505 0 1 4 5 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_0 G r0_6))
                · exact Or.inr (fast10 113610483538465 0 1 4 8 9 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 94845770701345 0 1 8 9 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
      · rcases e19 G with r1_11|b1_11
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 151066922647665 0 6 4 5 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e43 G with r5_7|b5_7
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 3301060330785 0 1 10 3 2 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
              · rcases e49 G with r6_9|b6_9
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 52779083580705 0 1 11 3 2 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 74247257260065 0 1 10 11 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 3807896666145 0 1 10 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 24031740705 0 1 2 3 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 582310232865 0 1 2 6 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                            · exact Or.inr (fast10 169833748836865 0 2 3 5 4 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169904616915745 0 1 2 3 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169760847573505 0 2 3 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169623298650625 0 2 3 9 8 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e46 G with r5_10|b5_10
          · rcases e43 G with r5_7|b5_7
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 113252172321825 0 1 6 2 3 11 10 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_0 G r0_7))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 129965866616865 0 1 9 8 5 10 11 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_0 G r0_6))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 6820564334625 0 1 9 8 5 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_0 G r0_6))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 113548525043745 0 1 6 9 8 11 10 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_0 G r0_7))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 129965867139105 0 1 9 8 5 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167496266022945 0 1 6 7 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 582293455905 0 1 6 2 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                              · exact Or.inr (fast10 57608405350945 0 1 11 10 8 9 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                        · exact Or.inr (fast10 53147007949345 0 1 11 7 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 53220097956385 0 1 11 7 6 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 53357458135585 0 1 11 7 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 59669988547105 0 1 11 9 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 88404436490785 0 1 6 7 11 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_562 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (r0_7 : G.red 0 7) (b4_8 : G.blue 4 8) (b9_11 : G.blue 9 11) (r0_6 : G.red 0 6) (r1_7 : G.red 1 7) (r1_10 : G.red 1 10) (r2_6 : G.red 2 6) (b5_8 : G.blue 5 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e14 G with r1_6|b1_6
  · rcases e31 G with r3_7|b3_7
    · rcases e47 G with r5_11|b5_11
      · exact Or.inl (fast9 150633721508880 1 7 3 2 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10))
      · rcases e46 G with r5_10|b5_10
        · exact Or.inl (fast9 3301056022305 0 1 10 5 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
        · rcases e16 G with r1_8|b1_8
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 208679569185 0 1 9 5 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
            · rcases e49 G with r6_9|b6_9
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 208648111905 0 1 9 6 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_0 G r0_7))
                · rcases e19 G with r1_11|b1_11
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 167341925099280 1 8 9 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 150849250682640 1 8 9 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 75881703835425 0 1 8 11 10 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 3670385133345 0 1 10 6 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_0 G r0_7))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 57589421344545 0 1 11 10 6 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 290263041825 0 1 8 9 6 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_0 G r0_7))
                                    · rcases e42 G with r5_6|b5_6
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 75868819130145 0 1 4 11 10 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                                        · rcases e11 G with r1_3|b1_3
                                          · rcases e39 G with r4_9|b4_9
                                            · exact Or.inl (fast9 290302820385 0 1 8 9 4 5 6 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_3 G r3_6) r3_7 (r7_0 G r0_7))
                                            · rcases e48 G with r6_8|b6_8
                                              · rcases e35 G with r3_11|b3_11
                                                · exact Or.inl (fast9 129744876306465 0 1 4 5 6 10 11 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_0 G r0_7))
                                                · rcases e13 G with r1_5|b1_5
                                                  · rcases e58 G with r9_10|b9_10
                                                    · exact Or.inl (fast9 5787837564705 0 1 8 9 10 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                                                    · rcases e10 G with r1_2|b1_2
                                                      · rcases e40 G with r4_10|b4_10
                                                        · exact Or.inl (fast9 5500078163745 0 1 5 4 10 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                                                        · rcases e37 G with r4_7|b4_7
                                                          · exact Or.inl (fast9 654032843280 1 2 3 7 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                                                          · rcases e51 G with r6_11|b6_11
                                                            · rcases e43 G with r5_7|b5_7
                                                              · exact Or.inl (fast9 654031860240 1 2 3 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                                                              · rcases e52 G with r7_8|b7_8
                                                                · exact Or.inl (fast9 434992853520 1 2 3 7 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                                                                · rcases e7 G with r0_9|b0_9
                                                                  · rcases e32 G with r3_8|b3_8
                                                                    · exact Or.inl (fast9 652923336225 0 1 4 5 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                                                    · rcases e8 G with r0_10|b0_10
                                                                      · exact Or.inl (fast9 150772260033585 0 9 1 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_1 G r1_9) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                                      · exact Or.inr (fast10 169906226409985 0 2 3 5 4 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                                                  · exact Or.inr (fast10 132668859953665 0 2 3 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                            · exact Or.inr (fast10 134794699874560 2 3 5 4 7 6 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_2 G b2_10))
                                                      · rcases e2 G with r0_4|b0_4
                                                        · rcases e6 G with r0_8|b0_8
                                                          · exact Or.inl (fast9 588531258945 0 4 5 1 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                                          · exact Or.inr (fast10 167649759085345 0 1 2 3 5 4 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                                        · exact Or.inr (fast10 167632579478305 0 1 2 3 5 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 148803440384545 0 1 5 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 169696426205440 2 3 5 4 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
                                          · exact Or.inr (fast10 151139903683105 0 1 3 5 4 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                      · rcases e34 G with r3_10|b3_10
                                        · rcases e7 G with r0_9|b0_9
                                          · exact Or.inl (fast9 111703543006065 0 6 2 3 10 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11) r1_8 (r8_9 G) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 132668943512065 0 2 3 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 109214451769600 2 3 10 8 9 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                                  · exact Or.inr (fast10 113610483538465 0 1 4 8 9 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 134576512180480 2 3 5 4 8 9 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_2 G b2_10))
                      · exact Or.inr (fast10 99399562174720 2 3 6 7 11 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_2 G b2_10))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e33 G with r3_9|b3_9
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 74101221783585 0 1 10 11 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_0 G r0_6))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 287890232865 0 1 8 9 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 111053140952865 0 1 6 4 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 3743466934305 0 1 10 4 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · exact Or.inr (fast10 52803494451745 0 1 11 7 6 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 59669989530145 0 1 11 9 8 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 57754430904865 0 1 11 10 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 59669988547105 0 1 11 9 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · rcases e26 G with r2_10|b2_10
                · rcases e19 G with r1_11|b1_11
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 7186319164785 0 6 7 3 2 10 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_1 G r1_10) r1_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 111714116841985 0 2 3 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 53220105820705 0 1 11 7 6 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 169760850714880 2 3 5 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
          · rcases e28 G with r3_4|b3_4
            · rcases e42 G with r5_6|b5_6
              · rcases e37 G with r4_7|b4_7
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 223498167585 0 1 9 8 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 73667438929185 0 1 10 11 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 208680552225 0 1 9 4 5 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                      · exact Or.inr (fast10 92784187382305 0 1 8 10 11 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 88250312530465 0 1 8 9 11 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 88250429512225 0 1 8 9 11 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 94845770701345 0 1 8 9 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
    · rcases e13 G with r1_5|b1_5
      · rcases e2 G with r0_4|b0_4
        · rcases e57 G with r8_11|b8_11
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 94781497147425 0 1 9 8 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 130396331311185 0 4 6 7 1 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 95284931080705 0 2 3 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e35 G with r3_11|b3_11
            · exact Or.inl (fast9 111050828707905 0 4 5 1 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
            · rcases e12 G with r1_4|b1_4
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 298903037745 0 4 1 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_1 G r1_4) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e19 G with r1_11|b1_11
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 75868852610865 0 4 1 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_1 G r1_4) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 363327547185 0 4 1 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_1 G r1_4) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e58 G with r9_10|b9_10
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 111338596073505 0 1 8 9 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 3595015030305 0 1 10 9 8 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 95041589739585 0 4 5 1 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 5787871544865 0 1 8 9 10 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_2 G r2_10) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 169760850714880 2 3 5 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
                                    · exact Or.inr (fast10 148804319453440 2 3 7 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 94560553404225 0 4 5 1 11 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 287856686625 0 1 8 9 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 433919112225 0 1 3 2 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e50 G with r6_10|b6_10
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 94558127404065 0 1 3 2 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e42 G with r5_6|b5_6
                                            · rcases e6 G with r0_8|b0_8
                                              · exact Or.inl (fast9 588531258945 0 4 5 1 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                              · rcases e41 G with r4_11|b4_11
                                                · exact Or.inl (fast9 129742465938465 0 1 3 2 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                                · rcases e48 G with r6_8|b6_8
                                                  · rcases e47 G with r5_11|b5_11
                                                    · exact Or.inl (fast9 129742464955425 0 1 3 2 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                                    · rcases e7 G with r0_9|b0_9
                                                      · exact Or.inl (fast9 652955768385 0 4 5 1 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                                      · rcases e10 G with r1_2|b1_2
                                                        · rcases e37 G with r4_7|b4_7
                                                          · rcases e1 G with r0_3|b0_3
                                                            · exact Or.inl (fast9 362766934065 0 3 1 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_1 G r1_3) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                                            · rcases e30 G with r3_6|b3_6
                                                              · rcases e25 G with r2_9|b2_9
                                                                · exact Or.inl (fast9 298877190945 0 1 2 9 8 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) r4_7 (r7_0 G r0_7))
                                                                · rcases e51 G with r6_11|b6_11
                                                                  · rcases e46 G with r5_10|b5_10
                                                                    · exact Or.inl (fast9 6599577453345 0 1 2 3 6 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_0 G r0_7))
                                                                    · exact Or.inr (fast10 95284931080705 0 2 3 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                                                  · exact Or.inr (fast10 106280132227585 0 2 3 7 6 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                                              · exact Or.inr (fast10 106280383885825 0 2 3 6 7 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                                          · exact Or.inr (fast10 132668859953665 0 2 3 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                        · exact Or.inr (fast10 167843033596705 0 1 2 3 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 99610612998400 2 3 5 4 11 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_2 G b2_10))
                                            · exact Or.inr (fast10 134794952515840 2 3 4 5 6 7 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_2 G b2_10))
                                        · exact Or.inr (fast10 134576513163520 2 3 4 5 8 9 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_2 G b2_10))
                                    · exact Or.inr (fast10 151139904666145 0 1 3 4 5 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                · exact Or.inr (fast10 169760850714880 2 3 5 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 95041589739585 0 4 5 1 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 95074480894465 0 2 3 7 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 92949125804545 0 2 3 10 11 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 92842566484065 0 4 5 10 11 1 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 132230852680225 0 1 8 9 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 129757410007585 0 1 8 4 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e58 G with r9_10|b9_10
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 3597413056545 0 1 10 9 8 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                        · exact Or.inr (fast10 52803494451745 0 1 11 7 6 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 57543980718625 0 1 11 10 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 53075066133025 0 1 11 9 8 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 123581245921825 0 1 4 5 8 9 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · rcases e58 G with r9_10|b9_10
          · rcases e51 G with r6_11|b6_11
            · rcases e30 G with r3_6|b3_6
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 3597437793825 0 1 10 9 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e10 G with r1_2|b1_2
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 148868012458785 0 1 2 3 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 113838192083745 0 1 2 3 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 517885723425 0 1 2 6 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 130088523989025 0 1 4 5 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 123581245921825 0 1 4 5 8 9 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 95138904420865 0 2 3 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 106069864629025 0 1 2 3 7 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 106069931733505 0 2 3 6 7 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 106069680075265 0 2 3 7 6 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 95074479911425 0 2 3 7 11 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 123581244938785 0 1 5 4 8 9 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 88404444355105 0 1 6 7 11 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_563 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (_r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (r0_7 : G.red 0 7) (b4_8 : G.blue 4 8) (b9_11 : G.blue 9 11) (r0_6 : G.red 0 6) (_r1_7 : G.red 1 7) (_r1_10 : G.red 1 10) (b2_6 : G.blue 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e58 G with r9_10|b9_10
  · rcases e13 G with r1_5|b1_5
    · rcases e40 G with r4_10|b4_10
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 6960400760865 0 1 5 8 9 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
        · rcases e53 G with r7_9|b7_9
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 111632914317345 0 1 5 4 10 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167608501665825 0 1 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e11 G with r1_3|b1_3
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 8248758776865 0 1 3 2 5 4 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_0 G r0_7))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e16 G with r1_8|b1_8
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 94560550597665 0 1 3 2 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 113801925230625 0 1 6 4 5 11 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_0 G r0_7))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 8130524623905 0 1 3 2 8 9 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 76487042936865 0 1 3 11 10 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 5051727020145 0 6 7 10 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 132377774137600 2 3 5 4 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                            · exact Or.inr (fast10 176074739967745 0 9 8 4 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 175937301014305 0 1 8 4 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 176574752576545 0 1 6 2 3 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                · rcases e3 G with r0_5|b0_5
                  · rcases e43 G with r5_7|b5_7
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 5942493315105 0 1 5 4 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 582239937825 0 1 5 4 2 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 483338249505 0 1 5 4 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 130041023314465 0 1 3 9 8 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                        · exact Or.inr (fast10 175954481984545 0 1 3 2 4 5 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 175962217526305 0 1 3 2 6 7 5 4 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 b8_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 123181367637025 0 1 3 2 6 7 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 130316189835520 2 3 5 4 8 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6))
      · exact Or.inr (fast10 146744439742720 2 3 5 4 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
    · exact Or.inr (fast10 123581395896865 0 1 5 4 8 9 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
  · exact Or.inr (fast10 148870448554240 2 3 5 4 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))

theorem b910_564 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (b0_7 : G.blue 0 7) (r4_9 : G.red 4 9) (r2_8 : G.red 2 8) (r1_6 : G.red 1 6) (r5_9 : G.red 5 9) (r4_8 : G.red 4 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e31 G with r3_7|b3_7
  · exact Or.inl (fast9 645092820240 1 6 7 3 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_1 G r1_9))
  · rcases e1 G with r0_3|b0_3
    · exact Or.inl (fast9 442437507105 0 1 6 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
    · rcases e41 G with r4_11|b4_11
      · rcases e34 G with r3_10|b3_10
        · exact Or.inl (fast9 76519171122960 1 6 4 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
        · rcases e42 G with r5_6|b5_6
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 151002515177505 0 1 6 5 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 88613802239760 1 6 5 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 95210871981840 1 6 5 4 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e2 G with r0_4|b0_4
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 506865468705 0 1 6 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 148641927462945 0 1 9 5 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 507939194145 0 1 6 7 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 148778798088225 0 1 6 7 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 433933857825 0 1 3 2 8 9 5 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 57690091487265 0 1 11 10 6 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 141107980207905 0 1 6 7 9 8 2 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 369422337825 0 1 6 5 9 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_0 G r0_4))
                                          · rcases e6 G with r0_8|b0_8
                                            · exact Or.inl (fast9 383382915105 0 1 6 7 9 5 4 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_8 (r8_0 G r0_8))
                                            · rcases e49 G with r6_9|b6_9
                                              · rcases e58 G with r9_10|b9_10
                                                · exact Or.inl (fast9 57519939059745 0 1 11 10 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 97420176274465 0 1 3 2 11 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 113912599032865 0 1 3 2 7 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 113251115940385 0 1 3 6 7 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 150635077130785 0 1 4 5 3 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e40 G with r4_10|b4_10
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 167342214938640 1 8 9 5 6 7 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_1 G r1_11))
                                    · exact Or.inr (fast10 150922298685985 0 1 8 9 7 6 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 132310817636385 0 1 6 5 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 169841801900545 0 2 3 5 4 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                · rcases e13 G with r1_5|b1_5
                                  · rcases e16 G with r1_8|b1_8
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 433933857825 0 1 3 2 8 9 5 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_4 G r4_6) (r4_0 G r0_4))
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 507687535905 0 1 7 6 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                          · exact Or.inr (fast10 129744675093025 0 1 3 5 4 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 6894236703265 0 1 7 9 8 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 11284230272545 0 1 8 9 7 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                                  · exact Or.inr (fast10 6006515214625 0 1 5 4 10 8 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 11585410258465 0 1 4 5 3 2 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e53 G with r7_9|b7_9
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 433933857825 0 1 3 2 8 9 5 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_4 G r4_6) (r4_0 G r0_4))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 237389809185 0 1 9 7 6 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) r2_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 148867912369185 0 1 6 2 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 57546814554145 0 1 11 10 9 8 5 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) b3_6 (b6_7 G) (b7_0 G b0_7))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 379081811745 0 1 6 7 9 3 2 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_0 G r0_4))
                                · exact Or.inr (fast10 130041023314465 0 1 3 9 8 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                          · exact Or.inr (fast10 57610409646625 0 1 11 10 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 59956283852065 0 1 11 3 2 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e7 G with r0_9|b0_9
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 111670282616865 0 1 6 7 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 74320215082785 0 1 10 11 4 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 644299982625 0 1 6 5 4 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                              · rcases e43 G with r5_7|b5_7
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 652925678625 0 1 3 2 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 653745522465 0 1 7 5 4 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 76373923889185 0 1 7 11 10 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 130040882409985 0 2 3 9 8 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e44 G with r5_8|b5_8
                              · rcases e19 G with r1_11|b1_11
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 95210892951585 0 1 6 4 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 644300965665 0 1 6 4 5 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 4834676865025 0 4 5 10 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 57176594482465 0 1 11 10 2 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 113285476786945 0 3 2 6 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 129743254619425 0 1 7 6 2 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e21 G with r2_5|b2_5
                          · rcases e37 G with r4_7|b4_7
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 111601564197120 2 3 6 7 10 11 4 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_5 G r5_9) (r5_2 G r2_5))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 588467619105 0 1 6 3 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 132559909827600 1 6 3 2 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 628768588560 1 8 2 3 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_1 G r1_9))
                                    · exact Or.inr (fast10 111340326387745 0 1 8 9 10 11 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 132668859953665 0 2 3 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 132668858717185 0 4 5 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 132668942598145 0 4 5 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 7179728995585 0 4 5 3 2 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
          · rcases e7 G with r0_9|b0_9
            · rcases e19 G with r1_11|b1_11
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 95210885613345 0 1 6 4 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 111670282616865 0 1 6 7 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 88613815871265 0 1 6 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 645378016545 0 1 6 7 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 57827440027425 0 1 11 10 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 158626866558480 1 6 7 9 8 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_11 (r11_1 G r1_11))
                              · rcases e16 G with r1_8|b1_8
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 74320114444065 0 1 10 11 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 144038008494625 0 1 10 4 5 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 10184818166305 0 1 8 9 7 6 5 4 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_0 G b0_2))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e18 G with r1_10|b1_10
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 644304291105 0 1 6 3 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                                · rcases e15 G with r1_7|b1_7
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 520570079265 0 1 7 6 4 5 9 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) r2_8 (r8_0 G r0_8))
                                      · exact Or.inr (fast10 132668943704320 2 3 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                                    · exact Or.inr (fast10 150678027907585 0 2 3 4 5 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 150633971087905 0 1 7 6 5 4 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                              · exact Or.inr (fast10 73669836954145 0 1 10 11 3 4 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                            · exact Or.inr (fast10 4413775635745 0 1 8 10 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 150634791926305 0 1 4 5 6 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
              · rcases e33 G with r3_9|b3_9
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 644300965665 0 1 6 4 5 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 57198350735905 0 1 11 10 8 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 57611240108065 0 1 11 10 8 9 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_5 b5_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 132668943512065 0 2 3 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · rcases e53 G with r7_9|b7_9
        · rcases e13 G with r1_5|b1_5
          · rcases e7 G with r0_9|b0_9
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 652922349345 0 1 5 4 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e16 G with r1_8|b1_8
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 654532937505 0 1 5 4 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 74315819669025 0 1 10 11 3 2 8 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_4 G r4_8) r4_9 (r9_0 G r0_9))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 3942788842785 0 1 10 3 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 74311533004065 0 1 10 11 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 74288024911905 0 1 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 635714364705 0 1 6 8 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 642215457825 0 1 3 2 8 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e50 G with r6_10|b6_10
                                        · rcases e9 G with r0_11|b0_11
                                          · exact Or.inl (fast9 167559679967265 0 1 5 4 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e57 G with r8_11|b8_11
                                            · exact Or.inl (fast9 130395294400545 0 1 5 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                            · rcases e33 G with r3_9|b3_9
                                              · exact Or.inl (fast9 644332422945 0 1 5 4 6 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                              · rcases e43 G with r5_7|b5_7
                                                · exact Or.inl (fast9 649669773345 0 1 6 7 5 4 8 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_2 G r2_8) r2_9 (r9_0 G r0_9))
                                                · exact Or.inr (fast10 130041419149345 0 1 3 9 8 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
                                        · exact Or.inr (fast10 113252253317665 0 1 3 4 5 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 95140655936545 0 1 3 2 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 113286897283585 0 2 3 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 132667837661440 2 7 6 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                    · exact Or.inr (fast10 73669835848225 0 1 10 11 4 5 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                · exact Or.inr (fast10 92374704750625 0 1 8 10 11 4 5 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 637922403600 1 5 4 8 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_1 G r1_9))
              · exact Or.inr (fast10 132667837661185 0 7 6 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e50 G with r6_10|b6_10
            · rcases e33 G with r3_9|b3_9
              · rcases e7 G with r0_9|b0_9
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 93011862120225 0 1 6 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 167357817626880 2 3 9 5 4 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167357813114145 0 1 9 3 2 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 93011868844065 0 1 6 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e49 G with r6_9|b6_9
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 572364191265 0 1 6 7 8 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 57824839729185 0 1 11 10 6 7 8 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_4 G r4_8) r4_9 (r9_0 G r0_9))
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 642215457825 0 1 3 2 8 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 6844152357120 2 3 9 5 4 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_2 G r2_8))
                                        · rcases e22 G with r2_6|b2_6
                                          · rcases e59 G with r9_11|b9_11
                                            · rcases e42 G with r5_6|b5_6
                                              · exact Or.inl (fast9 644299982625 0 1 6 5 4 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                              · exact Or.inr (fast10 94560844198945 0 1 3 2 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 97199415964705 0 1 3 2 11 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 131943100920865 0 1 3 2 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 167570836571425 0 1 5 3 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                              · exact Or.inr (fast10 186334307172385 0 1 5 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 94590215690785 0 1 5 4 11 10 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 94590618345505 0 1 5 4 11 10 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                · rcases e21 G with r2_5|b2_5
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 74285795792400 1 6 10 11 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_1 G r1_9))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 636500674320 1 6 7 8 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_1 G r1_9))
                      · exact Or.inr (fast10 94590215690785 0 1 5 4 11 10 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 132668858586145 0 1 5 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 95137824021025 0 1 5 4 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 94560268360225 0 1 5 4 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 113905221579265 0 2 3 5 4 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))

theorem b910_565 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (b0_7 : G.blue 0 7) (r4_9 : G.red 4 9) (r2_8 : G.red 2 8) (r1_6 : G.red 1 6) (r5_9 : G.red 5 9) (b4_8 : G.blue 4 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · rcases e10 G with r1_2|b1_2
    · rcases e34 G with r3_10|b3_10
      · exact Or.inl (fast9 92977561547280 1 2 3 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_1 G r1_9))
      · rcases e58 G with r9_10|b9_10
        · rcases e15 G with r1_7|b1_7
          · rcases e35 G with r3_11|b3_11
            · exact Or.inl (fast9 76281169785360 1 2 3 11 10 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_1 G r1_7))
            · rcases e42 G with r5_6|b5_6
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 442437507105 0 1 6 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 132559976804880 1 2 3 4 5 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 111338564616720 1 2 8 9 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 10445452100385 0 1 2 3 6 4 5 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_0 G r0_10))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 588502156065 0 1 2 3 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167606888055585 0 1 2 3 6 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 113799546815265 0 1 2 3 6 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_0 G r0_5))
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 113799537967905 0 1 2 3 6 11 10 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_0 G r0_4))
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 434756846625 0 1 7 2 8 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_0 G r0_6))
                                      · exact Or.inr (fast10 148462427779585 0 2 3 5 4 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 111714115797025 0 1 5 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 129766534711585 0 1 5 4 8 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 129766685704225 0 1 5 4 8 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 75894916329985 0 2 3 11 10 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 75892886313505 0 1 7 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 167635262452225 0 2 3 5 4 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
    · exact Or.inr (fast10 167158522200865 0 1 2 3 5 4 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
  · exact Or.inr (fast10 148462679437825 0 2 3 5 4 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))

theorem b910_566 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (b0_7 : G.blue 0 7) (r4_9 : G.red 4 9) (r2_8 : G.red 2 8) (r1_6 : G.red 1 6) (b5_9 : G.blue 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · rcases e51 G with r6_11|b6_11
    · rcases e4 G with r0_6|b0_6
      · rcases e10 G with r1_2|b1_2
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 148434227381025 0 1 2 3 4 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 148794998391585 0 1 2 8 9 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
            · rcases e15 G with r1_7|b1_7
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 141098424337185 0 1 2 8 9 4 5 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_0 G r0_6))
                · rcases e49 G with r6_9|b6_9
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 296413066785 0 1 6 9 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 148657559069985 0 1 9 8 2 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 363083465505 0 1 2 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 148640379459105 0 1 9 4 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                              · rcases e30 G with r3_6|b3_6
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 148846537949985 0 1 2 3 4 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 140960978134305 0 1 9 8 2 3 4 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 444680454945 0 1 2 3 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 113840797069825 0 2 3 5 4 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                · exact Or.inr (fast10 113903952474625 0 2 3 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 297309599265 0 1 7 9 8 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_6 (r6_0 G r0_6))
                              · exact Or.inr (fast10 57610283817505 0 1 11 10 8 9 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 4916284568065 0 2 3 10 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 7179730235905 0 2 3 5 4 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 76373922191905 0 1 7 11 10 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 167570838668065 0 1 2 3 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
      · exact Or.inr (fast10 148806024835585 0 2 3 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 148806276493825 0 2 3 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
  · exact Or.inr (fast10 167570838925825 0 2 3 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))

theorem b910_567 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (b0_7 : G.blue 0 7) (_r4_9 : G.red 4 9) (r2_8 : G.red 2 8) (b1_6 : G.blue 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e40 G with r4_10|b4_10
  · rcases e44 G with r5_8|b5_8
    · rcases e33 G with r3_9|b3_9
      · rcases e41 G with r4_11|b4_11
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 10127540765985 0 1 9 3 2 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_0 G r0_10))
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 158561610515745 0 1 9 3 2 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_0 G r0_11))
            · rcases e53 G with r7_9|b7_9
              · rcases e12 G with r1_4|b1_4
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 443791153185 0 1 4 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 232087110945 0 1 9 3 2 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 105799095886080 2 3 9 7 6 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_2 G r2_8))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e38 G with r4_8|b4_8
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 6843049386240 2 3 9 7 6 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_2 G r2_8))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 57764995211520 2 3 11 10 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                              · rcases e25 G with r2_9|b2_9
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 74257669628160 2 3 10 11 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 111296570138880 2 3 9 7 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_2 G r2_8))
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e6 G with r0_8|b0_8
                                          · exact Or.inl (fast9 383980684065 0 1 2 3 9 7 6 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_0 G r0_8))
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 345335415585 0 1 2 3 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                            · rcases e18 G with r1_10|b1_10
                                              · exact Or.inl (fast9 150909414224400 1 2 3 9 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_1 G r1_10))
                                              · rcases e37 G with r4_7|b4_7
                                                · rcases e30 G with r3_6|b3_6
                                                  · exact Or.inl (fast9 654252061200 1 2 3 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                                                  · rcases e20 G with r2_4|b2_4
                                                    · rcases e2 G with r0_4|b0_4
                                                      · rcases e31 G with r3_7|b3_7
                                                        · exact Or.inl (fast9 443732804385 0 1 2 3 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                                        · rcases e49 G with r6_9|b6_9
                                                          · rcases e26 G with r2_10|b2_10
                                                            · exact Or.inl (fast9 92773559108385 0 1 2 10 11 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                                            · rcases e7 G with r0_9|b0_9
                                                              · exact Or.inl (fast9 637925720865 0 1 2 8 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                                              · exact Or.inr (fast10 97483996817185 0 1 6 7 11 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                          · exact Or.inr (fast10 130040922675745 0 1 6 9 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                                      · rcases e27 G with r2_11|b2_11
                                                        · rcases e49 G with r6_9|b6_9
                                                          · rcases e31 G with r3_7|b3_7
                                                            · exact Or.inl (fast9 654000402960 1 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                                                            · rcases e23 G with r2_7|b2_7
                                                              · exact Or.inl (fast9 167422714118400 2 7 6 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11))
                                                              · exact Or.inr (fast10 92360647804705 0 1 6 10 11 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                                          · exact Or.inr (fast10 130038785277985 0 1 6 9 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                                                        · exact Or.inr (fast10 111051808605985 0 1 6 7 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                                    · exact Or.inr (fast10 111051809585185 0 1 6 7 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 150677173399585 0 1 6 7 4 5 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 146742976748065 0 1 6 7 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                    · rcases e7 G with r0_9|b0_9
                                      · rcases e37 G with r4_7|b4_7
                                        · rcases e59 G with r9_11|b9_11
                                          · rcases e30 G with r3_6|b3_6
                                            · exact Or.inl (fast9 653992879905 0 1 4 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                            · rcases e11 G with r1_3|b1_3
                                              · exact Or.inl (fast9 642215457825 0 1 3 2 8 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                              · rcases e31 G with r3_7|b3_7
                                                · exact Or.inl (fast9 642102031905 0 1 4 5 8 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_7 r7_9 (r9_0 G r0_9))
                                                · rcases e49 G with r6_9|b6_9
                                                  · rcases e54 G with r7_10|b7_10
                                                    · exact Or.inl (fast9 6843301044480 2 3 9 6 7 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_2 G r2_8))
                                                    · rcases e20 G with r2_4|b2_4
                                                      · rcases e18 G with r1_10|b1_10
                                                        · exact Or.inl (fast9 3942785517345 0 1 10 4 5 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                        · rcases e2 G with r0_4|b0_4
                                                          · rcases e15 G with r1_7|b1_7
                                                            · exact Or.inl (fast9 645055940385 0 1 7 4 5 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                            · rcases e19 G with r1_11|b1_11
                                                              · exact Or.inl (fast9 53420808767265 0 1 11 4 5 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                              · rcases e28 G with r3_4|b3_4
                                                                · rcases e48 G with r6_8|b6_8
                                                                  · exact Or.inl (fast9 646510232865 0 1 4 3 2 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_0 G r0_9))
                                                                  · rcases e58 G with r9_10|b9_10
                                                                    · rcases e43 G with r5_7|b5_7
                                                                      · rcases e22 G with r2_6|b2_6
                                                                        · exact Or.inl (fast9 654537065505 0 1 4 2 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                                                                        · rcases e47 G with r5_11|b5_11
                                                                          · exact Or.inl (fast9 132561286397985 0 1 4 6 7 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                                                          · exact Or.inr (fast10 113286898008865 0 1 2 3 5 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                                                      · exact Or.inr (fast10 185853558145825 0 1 2 3 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                                                    · exact Or.inr (fast10 167635341820705 0 1 2 3 6 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                                                · rcases e46 G with r5_10|b5_10
                                                                  · rcases e21 G with r2_5|b2_5
                                                                    · exact Or.inl (fast9 76484784129825 0 1 4 11 10 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                                    · exact Or.inr (fast10 185819734565665 0 1 2 5 4 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                                  · exact Or.inr (fast10 183620998611745 0 1 2 3 4 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
                                                          · exact Or.inr (fast10 185819733312865 0 4 5 3 2 1 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_1 G b1_2) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                      · exact Or.inr (fast10 185819735548705 0 1 2 4 5 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                  · exact Or.inr (fast10 167570917311265 0 1 2 3 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 146744688001825 0 1 2 3 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 185819484013345 0 1 2 3 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 97484600787745 0 1 2 3 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 99545581119265 0 1 6 7 11 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 94589198835745 0 1 6 7 11 10 8 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                        · exact Or.inr (fast10 95138954125345 0 1 6 7 11 10 8 9 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_0 G b0_3))
                · exact Or.inr (fast10 169327060136545 0 2 3 5 4 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e35 G with r3_11|b3_11
                · rcases e42 G with r5_6|b5_6
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 57214996128000 2 3 11 10 4 7 6 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_2 G r2_8))
                    · exact Or.inr (fast10 186334476317185 0 2 3 5 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186334559875585 0 2 3 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 148804561050145 0 1 6 7 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · rcases e53 G with r7_9|b7_9
          · rcases e48 G with r6_8|b6_8
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 57764995211520 2 3 11 10 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
              · rcases e7 G with r0_9|b0_9
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3942785517345 0 1 10 4 5 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 113252537545345 0 2 3 5 4 11 10 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10) b1_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e10 G with r1_2|b1_2
                  · rcases e23 G with r2_7|b2_7
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 345335415585 0 1 2 3 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 10240930628385 0 1 2 3 9 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_0 G r0_10))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 167402088641040 1 2 3 9 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 10128698384640 2 3 9 7 6 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_2 G r2_10))
                            · exact Or.inr (fast10 97483996817185 0 1 6 7 11 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 132668368905505 0 1 6 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 132667250459425 0 1 2 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 111067913493025 0 1 6 8 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 113905221579265 0 2 3 5 4 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
      · exact Or.inr (fast10 95138944686625 0 1 6 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 94589197261345 0 1 6 7 11 10 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 94559132949025 0 1 6 7 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_568 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (b0_7 : G.blue 0 7) (r4_9 : G.red 4 9) (b2_8 : G.blue 2 8) (r1_4 : G.red 1 4) (r6_11 : G.red 6 11) (r9_10 : G.red 9 10) (r1_5 : G.red 1 5) (r4_10 : G.red 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e52 G with r7_8|b7_8
  · exact Or.inl (fast9 93013793767440 1 5 4 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
  · rcases e1 G with r0_3|b0_3
    · rcases e23 G with r2_7|b2_7
      · exact Or.inl (fast9 92360956680225 0 1 4 10 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
      · rcases e31 G with r3_7|b3_7
        · exact Or.inl (fast9 111327817469985 0 1 4 9 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 111325669988385 0 1 4 9 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
          · rcases e49 G with r6_9|b6_9
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 130086036805665 0 1 4 6 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 113799540805665 0 1 5 4 6 11 10 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_0 G r0_3))
                · rcases e37 G with r4_7|b4_7
                  · rcases e19 G with r1_11|b1_11
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 8110056118305 0 1 4 7 6 9 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_9 r9_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 94764226025505 0 1 9 6 11 10 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 148806023921920 2 4 5 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                    · exact Or.inr (fast10 57611231721505 0 1 11 10 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 186333705560320 2 6 7 4 5 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
            · rcases e47 G with r5_11|b5_11
              · rcases e38 G with r4_8|b4_8
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 130103149565985 0 1 4 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 57546272866320 1 5 11 10 9 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) (r6_1 G r1_6))
                      · exact Or.inr (fast10 130041459546145 0 1 6 9 8 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 186334307426560 2 3 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                · rcases e15 G with r1_7|b1_7
                  · rcases e9 G with r0_11|b0_11
                    · rcases e46 G with r5_10|b5_10
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 94558074673185 0 1 4 6 11 10 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 167126932791345 0 3 1 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_1 G r1_3) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 582661583905 0 1 3 2 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 76520117182720 2 3 7 11 10 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
                    · exact Or.inr (fast10 176431221256705 0 2 3 5 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 370248489505 0 1 7 6 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 95140660130305 0 2 3 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
    · rcases e42 G with r5_6|b5_6
      · rcases e6 G with r0_8|b0_8
        · exact Or.inl (fast9 113838196457505 0 1 4 5 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
        · rcases e37 G with r4_7|b4_7
          · rcases e32 G with r3_8|b3_8
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 654247622160 1 4 5 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 88613835666960 1 4 5 6 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 r6_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e14 G with r1_6|b1_6
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 362800362000 1 2 3 8 9 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_5 G r5_6) (r5_1 G r1_5))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 653712848400 1 4 7 6 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_7 (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 76519187838480 1 4 6 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 111327820972065 0 1 5 9 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 93011914747920 1 5 4 10 11 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_1 G r1_9))
                              · exact Or.inr (fast10 92360714912545 0 1 2 10 11 7 6 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 167570838668065 0 1 2 3 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 92567406968865 0 1 9 10 11 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 76519140652560 1 4 5 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                        · exact Or.inr (fast10 6619678803745 0 1 6 7 8 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 150677174117665 0 1 6 7 2 3 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
            · rcases e2 G with r0_4|b0_4
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 130103287283745 0 1 5 8 9 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e18 G with r1_10|b1_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 109148130312225 0 1 10 9 8 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 131942838780705 0 1 2 3 7 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 130086104285985 0 1 2 3 9 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 111050800841505 0 1 2 3 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                            · rcases e14 G with r1_6|b1_6
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 75868325425680 1 2 3 11 10 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) (r6_5 G r5_6) (r5_1 G r1_5))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 111338563633185 0 1 8 9 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 111327820972065 0 1 5 9 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 132559976804880 1 2 3 4 5 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
                                      · exact Or.inr (fast10 167416220250145 0 1 8 9 5 4 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                              · exact Or.inr (fast10 95147534613025 0 1 6 7 11 10 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 111327820972065 0 1 5 9 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                        · exact Or.inr (fast10 167570838668065 0 1 2 3 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 92565236451105 0 1 9 10 11 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_0 G r0_4))
                      · exact Or.inr (fast10 73694398945825 0 1 10 11 7 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 73711681046305 0 1 10 11 7 6 2 3 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 b5_8 (b8_0 G b0_8))
              · rcases e22 G with r2_6|b2_6
                · rcases e25 G with r2_9|b2_9
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167606892037665 0 1 4 5 6 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) r2_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 132559941035280 1 4 5 6 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 95039113405200 1 3 2 6 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5))
                          · rcases e43 G with r5_7|b5_7
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 151075545023760 1 4 5 6 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_1 G r1_10))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 10446773053200 1 4 5 6 7 3 2 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 r9_10 (r10_1 G r1_10))
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 150993990977040 1 4 5 8 9 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) r2_6 r6_11 (r11_10 G) (r10_1 G r1_10))
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 10446521394960 1 4 5 7 6 3 2 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 r9_10 (r10_1 G r1_10))
                                    · exact Or.inr (fast10 113285476790305 0 1 3 6 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 129766004503585 0 1 3 2 8 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 73694401169185 0 1 10 11 7 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 167570836702465 0 4 5 3 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                · exact Or.inr (fast10 150678025684225 0 4 5 3 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
          · rcases e10 G with r1_2|b1_2
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 9415732703760 1 2 3 7 6 5 4 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_1 G r1_9))
              · rcases e7 G with r0_9|b0_9
                · rcases e19 G with r1_11|b1_11
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 158690593616400 1 2 3 8 9 4 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 r6_11 (r11_1 G r1_11))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 9415732691745 0 1 2 7 6 5 4 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_0 G r0_9))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 9414658966305 0 1 2 3 6 5 4 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_0 G r0_9))
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 93011935690785 0 1 4 10 11 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 92979723436065 0 1 4 10 11 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e18 G with r1_10|b1_10
                                · rcases e16 G with r1_8|b1_8
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 97377482637345 0 1 4 5 11 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 164115137298465 0 1 8 9 10 4 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) r5_6 r6_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 185853557420545 0 2 3 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 92373481134625 0 1 8 10 11 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 3317418138145 0 1 10 8 6 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 130019800461840 1 2 3 9 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                            · exact Or.inr (fast10 130041418166785 0 2 3 9 8 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 113284868253985 0 1 7 4 5 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 57198772844065 0 1 11 10 8 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 132668859953665 0 2 3 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 150677927379745 0 1 2 3 5 4 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
      · rcases e7 G with r0_9|b0_9
        · rcases e16 G with r1_8|b1_8
          · rcases e19 G with r1_11|b1_11
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 132561317855265 0 1 4 5 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
              · rcases e25 G with r2_9|b2_9
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 620173228065 0 1 5 4 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 92979431933985 0 1 4 10 11 6 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 92977552914465 0 1 4 10 11 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 95176542615585 0 1 4 6 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 132561316741185 0 4 5 1 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                            · rcases e9 G with r0_11|b0_11
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 167608501665825 0 1 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 167606807189025 0 1 5 4 3 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 88613832586785 0 1 4 6 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 105841006478625 0 1 8 9 2 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 75892888536865 0 1 7 11 10 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 167126645504545 0 1 7 6 5 4 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                              · exact Or.inr (fast10 185852702517025 0 1 7 6 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 111069877641985 0 3 2 8 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                · rcases e28 G with r3_4|b3_4
                  · rcases e2 G with r0_4|b0_4
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 53396443264545 0 1 11 6 7 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 r4_9 (r9_0 G r0_9))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 132561313677345 0 1 4 3 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 132561316741185 0 4 5 1 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e9 G with r0_11|b0_11
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 97377482637345 0 1 4 5 11 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 167608501665825 0 1 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e32 G with r3_8|b3_8
                                    · exact Or.inl (fast9 167632576991265 0 1 5 4 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e41 G with r4_11|b4_11
                                      · rcases e20 G with r2_4|b2_4
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 76484781307425 0 1 5 11 10 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 r4_9 (r9_0 G r0_9))
                                          · rcases e14 G with r1_6|b1_6
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 132559971501345 0 1 4 3 2 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                              · rcases e30 G with r3_6|b3_6
                                                · exact Or.inl (fast9 132559971505185 0 1 4 2 3 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                                · rcases e38 G with r4_8|b4_8
                                                  · rcases e37 G with r4_7|b4_7
                                                    · exact Or.inl (fast9 132561316872225 0 1 5 4 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                                    · exact Or.inr (fast10 132668910280960 2 3 6 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                                                  · exact Or.inr (fast10 443264050465 0 1 7 6 2 9 8 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 95147534624545 0 1 6 7 11 10 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 589288613665 0 1 7 6 5 4 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 113284867270945 0 1 7 5 4 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 186333670692385 0 1 7 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 95138630117665 0 1 7 5 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 111276036063745 0 2 9 8 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 132668943704320 2 3 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
            · exact Or.inr (fast10 57198923249185 0 1 11 10 8 2 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 b5_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 92373598116385 0 1 8 10 11 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 132668943512065 0 2 3 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_569 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (_r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (b0_7 : G.blue 0 7) (r4_9 : G.red 4 9) (b2_8 : G.blue 2 8) (r1_4 : G.red 1 4) (r6_11 : G.red 6 11) (r9_10 : G.red 9 10) (r1_5 : G.red 1 5) (b4_10 : G.blue 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · rcases e7 G with r0_9|b0_9
    · rcases e52 G with r7_8|b7_8
      · exact Or.inl (fast9 111366474235920 1 5 4 9 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_1 G r1_8))
      · rcases e19 G with r1_11|b1_11
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 132561317855265 0 1 4 5 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
          · rcases e33 G with r3_9|b3_9
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 620173231905 0 1 5 4 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 167606873187600 1 5 4 6 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_1 G r1_11))
                · rcases e11 G with r1_3|b1_3
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 111669267674145 0 1 3 2 10 11 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_9 (r9_0 G r0_9))
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 95039918710800 1 3 7 6 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 167606809408545 0 1 3 2 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 167402625380385 0 1 3 9 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 113838195474465 0 1 5 4 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                              · rcases e15 G with r1_7|b1_7
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 167607682793505 0 1 7 6 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 95220507554305 0 2 3 7 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 9939434628385 0 1 7 6 2 3 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_0 G b0_8))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e45 G with r5_9|b5_9
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 88579515036705 0 1 3 2 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 130105701761040 1 5 4 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                                · exact Or.inr (fast10 185852418806785 0 7 6 2 3 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186252338409985 0 2 3 7 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185818345399585 0 1 7 6 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 129744675093025 0 1 3 5 4 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
            · rcases e4 G with r0_6|b0_6
              · rcases e10 G with r1_2|b1_2
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 132561313481505 0 1 2 3 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 148868016832545 0 1 4 5 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                    · exact Or.inr (fast10 167424811282945 0 2 3 9 8 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                · exact Or.inr (fast10 8068642915105 0 1 2 3 9 8 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 6896015061505 0 2 3 9 8 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 57215950354465 0 1 11 10 4 5 3 2 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_0 G b0_7))
    · exact Or.inr (fast10 57900997638145 0 7 11 10 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 167141343450145 0 1 8 2 3 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))

theorem b910_570 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (b0_7 : G.blue 0 7) (r4_9 : G.red 4 9) (b2_8 : G.blue 2 8) (r1_4 : G.red 1 4) (r6_11 : G.red 6 11) (b9_10 : G.blue 9 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e13 G with r1_5|b1_5
  · rcases e48 G with r6_8|b6_8
    · rcases e2 G with r0_4|b0_4
      · rcases e8 G with r0_10|b0_10
        · exact Or.inl (fast9 151002581041185 0 1 5 4 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e37 G with r4_7|b4_7
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 92938901717025 0 1 5 10 11 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
            · rcases e28 G with r3_4|b3_4
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 111703627019280 1 4 3 2 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 113473120469025 0 1 9 8 6 11 10 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_0 G r0_4))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 113475267919905 0 1 9 8 6 11 10 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_0 G r0_4))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 105776539076385 0 1 9 8 6 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_0 G r0_4))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 654563296545 0 1 4 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 652958118945 0 1 3 2 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 371632714785 0 1 3 2 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 111703627149345 0 1 3 4 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e16 G with r1_8|b1_8
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 106207111217265 0 5 4 7 6 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_1 G r1_11) r1_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e14 G with r1_6|b1_6
                                          · rcases e49 G with r6_9|b6_9
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 652955899425 0 1 5 4 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e57 G with r8_11|b8_11
                                                · exact Or.inl (fast9 123799580454945 0 1 3 4 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                                · exact Or.inr (fast10 92868620519425 0 5 4 10 11 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 7179730235905 0 2 3 5 4 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 9304034313505 0 1 6 7 2 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 167141343450145 0 1 8 2 3 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 57794783281185 0 1 11 10 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 111703630282785 0 1 5 4 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 652955899425 0 1 5 4 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 129745211963425 0 1 3 5 4 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 167562250826785 0 1 3 2 8 9 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                · exact Or.inr (fast10 167149934359585 0 1 3 2 8 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e40 G with r4_10|b4_10
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 132164840128545 0 1 9 8 5 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_6 r6_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 167276158870800 1 9 8 6 2 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_1 G r1_11))
                                  · exact Or.inr (fast10 169477383673345 0 9 8 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 57900997638145 0 7 11 10 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 132668943512065 0 2 3 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e53 G with r7_9|b7_9
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 370558605345 0 1 4 7 9 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 276324517665 0 1 5 9 7 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_0 G r0_4))
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 289206273825 0 1 8 9 7 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_0 G r0_4))
                              · exact Or.inr (fast10 167416219854625 0 1 8 9 5 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                        · exact Or.inr (fast10 57830129297185 0 1 11 10 5 3 2 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 507967537185 0 1 5 7 6 8 9 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_0 G r0_4))
                          · exact Or.inr (fast10 57546665658145 0 1 11 10 9 8 2 3 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_7 (b7_0 G b0_7))
                        · exact Or.inr (fast10 64361242588705 0 1 11 7 6 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
              · rcases e10 G with r1_2|b1_2
                · rcases e45 G with r5_9|b5_9
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 111052939936545 0 1 2 3 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 113475267919905 0 1 9 8 6 11 10 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_0 G r0_4))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 92977561535265 0 1 2 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 640059654945 0 1 2 3 8 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 654295057185 0 1 2 3 7 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 53357797834785 0 1 11 6 7 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 167635262452225 0 2 3 5 4 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                · exact Or.inr (fast10 167635260228865 0 5 4 3 2 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                          · exact Or.inr (fast10 57900996655105 0 7 11 10 5 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 506899022625 0 1 2 3 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 64425667094305 0 1 11 7 6 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 167570838925825 0 2 3 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                · rcases e49 G with r6_9|b6_9
                  · rcases e44 G with r5_8|b5_8
                    · rcases e52 G with r7_8|b7_8
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 73699047309345 0 1 10 11 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158837960343585 0 1 5 4 7 8 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_0 G r0_11))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 105916162179105 0 1 5 8 9 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                            · exact Or.inr (fast10 184271283503905 0 1 2 3 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 8287682904865 0 1 2 3 4 5 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                    · exact Or.inr (fast10 167158523183905 0 1 2 3 4 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                  · exact Or.inr (fast10 8249179194145 0 1 2 3 4 5 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
          · rcases e18 G with r1_10|b1_10
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 111703630151745 0 4 5 1 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 132668859953665 0 2 3 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 3597580989985 0 1 10 9 8 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_0 G b0_7))
      · exact Or.inr (fast10 167635261211905 0 4 5 3 2 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
    · rcases e40 G with r4_10|b4_10
      · rcases e11 G with r1_3|b1_3
        · rcases e47 G with r5_11|b5_11
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 148435237217040 1 3 2 7 6 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5))
            · rcases e38 G with r4_8|b4_8
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 93013793767440 1 5 4 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e3 G with r0_5|b0_5
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 141100003295265 0 1 4 8 9 7 6 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_0 G r0_5))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 148435237220385 0 1 3 7 6 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 111050801820705 0 1 3 2 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 140962564472865 0 1 9 8 4 7 6 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_0 G r0_5))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 148434163479585 0 1 3 2 6 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                · exact Or.inr (fast10 113839621546240 2 3 5 4 7 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6))
                              · exact Or.inr (fast10 57198772844065 0 1 11 10 8 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 113286897283585 0 2 3 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 127545905586960 1 3 2 10 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 88614644416545 0 1 7 6 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 111778539254785 0 5 3 2 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 76309499779105 0 1 7 11 10 9 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
              · exact Or.inr (fast10 167635262452225 0 2 3 5 4 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
          · exact Or.inr (fast10 95076235620865 0 2 3 5 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
        · rcases e41 G with r4_11|b4_11
          · rcases e4 G with r0_6|b0_6
            · rcases e47 G with r5_11|b5_11
              · rcases e38 G with r4_8|b4_8
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 70813427761185 0 1 5 11 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 111259138916385 0 1 9 4 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e18 G with r1_10|b1_10
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 158765482770465 0 1 5 4 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 141033992316705 0 1 4 9 8 3 2 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_0 G r0_6))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 141098416826145 0 1 4 8 9 3 2 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 87963233121825 0 1 4 5 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 123368798226465 0 1 9 8 4 5 11 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_2 G r2_11) r2_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast10 167635341816865 0 1 3 2 6 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                            · exact Or.inr (fast10 95076231427105 0 1 3 2 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 3596875766305 0 1 10 9 8 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 186398732726305 0 1 3 5 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 b5_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 167635262451745 0 1 3 5 4 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
              · exact Or.inr (fast10 95076235620385 0 1 3 5 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 148870445151265 0 1 3 2 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 113286897283105 0 1 3 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 7115305726465 0 2 3 5 4 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
  · exact Or.inr (fast10 167635261080865 0 1 5 3 2 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))

theorem b910_571 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (b0_7 : G.blue 0 7) (r4_9 : G.red 4 9) (b2_8 : G.blue 2 8) (r1_4 : G.red 1 4) (b6_11 : G.blue 6 11) (r1_5 : G.red 1 5) (r5_9 : G.red 5 9) (r0_4 : G.red 0 4) (r9_10 : G.red 9 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · rcases e23 G with r2_7|b2_7
    · rcases e27 G with r2_11|b2_11
      · exact Or.inl (fast9 92567149020705 0 1 9 10 11 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
      · rcases e35 G with r3_11|b3_11
        · exact Or.inl (fast9 132560994854160 1 4 6 7 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 4606218819105 0 1 9 10 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
          · rcases e49 G with r6_9|b6_9
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 345581525025 0 1 4 5 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 564369376545 0 1 8 3 2 7 6 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_0 G r0_4))
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 482488169505 0 1 3 2 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 276894930465 0 1 5 9 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 5787334805025 0 1 8 9 10 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_2 G r2_10) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · exact Or.inr (fast10 148733257856545 0 1 3 9 8 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 589575889680 1 3 2 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8))
              · exact Or.inr (fast10 95140655936545 0 1 3 2 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
    · rcases e14 G with r1_6|b1_6
      · rcases e31 G with r3_7|b3_7
        · rcases e27 G with r2_11|b2_11
          · exact Or.inl (fast9 132560994850320 1 4 6 7 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
          · rcases e35 G with r3_11|b3_11
            · exact Or.inl (fast9 113800578158625 0 1 6 7 3 11 10 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_0 G r0_4))
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 8247461893665 0 1 6 7 3 2 10 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_4 G r4_9) (r4_0 G r0_4))
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 550887839265 0 1 6 7 3 2 5 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_9 (r9_4 G r4_9) (r4_0 G r0_4))
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 276894934305 0 1 5 9 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 113838980931600 1 3 7 6 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                      · exact Or.inr (fast10 148806272300065 0 1 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 7079272722465 0 1 3 7 6 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 148806272300065 0 1 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 97484604186880 2 3 5 4 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
        · rcases e54 G with r7_10|b7_10
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 111631619653665 0 1 6 7 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167402628513825 0 1 5 9 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e38 G with r4_8|b4_8
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 111601562222625 0 1 6 7 10 11 5 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_4 G r4_9) (r4_0 G r0_4))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 94834894897185 0 1 5 9 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e11 G with r1_3|b1_3
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 94560013857825 0 1 3 2 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 76417786785825 0 1 3 11 10 7 6 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_0 G r0_4))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 6049042609185 0 1 3 2 10 7 6 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_0 G r0_4))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 148710645891105 0 1 5 9 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 7113878863905 0 1 5 6 7 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 134729707168000 2 3 7 6 5 4 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10))
                          · exact Or.inr (fast10 95140660130305 0 2 3 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 7113878863905 0 1 5 6 7 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                        · exact Or.inr (fast10 123581937759265 0 1 3 2 8 9 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_5 G b5_11) b5_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 148462679437825 0 2 3 5 4 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
          · rcases e41 G with r4_11|b4_11
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 148868986109985 0 1 6 7 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 148847516516385 0 1 6 7 5 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                · rcases e11 G with r1_3|b1_3
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 95039045317665 0 1 3 2 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 92947394994960 1 3 2 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8))
                      · rcases e3 G with r0_5|b0_5
                        · rcases e49 G with r6_9|b6_9
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 148846471099425 0 1 3 2 6 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 113800587313185 0 1 6 7 4 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_0 G r0_5))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 113838177583185 0 5 4 6 1 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_1 G r1_6) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 57198772844065 0 1 11 10 8 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_0 G b0_7))
                                · exact Or.inr (fast10 150677775266305 0 2 3 5 4 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 113800587313185 0 1 6 7 4 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_0 G r0_5))
                            · exact Or.inr (fast10 186334307426560 2 3 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 111328102916880 1 3 2 9 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_1 G r1_7))
                            · exact Or.inr (fast10 94588947699745 0 1 7 6 11 10 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
                          · exact Or.inr (fast10 148806274397185 0 5 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e3 G with r0_5|b0_5
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 76416067790625 0 1 4 11 10 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 130087103496225 0 1 6 7 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 92949366979105 0 1 3 10 11 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                      · exact Or.inr (fast10 129766407549985 0 1 3 2 8 10 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                    · exact Or.inr (fast10 148806272300065 0 1 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
            · rcases e53 G with r7_9|b7_9
              · rcases e18 G with r1_10|b1_10
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 76293517934625 0 1 8 11 10 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 74148324398625 0 1 10 11 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 76280636178465 0 1 5 11 10 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 95039045317665 0 1 3 2 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167608501665825 0 1 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 345334428705 0 1 3 2 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 383980680225 0 1 3 2 9 7 6 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_0 G r0_8))
                                      · exact Or.inr (fast10 148462679437825 0 2 3 5 4 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 150677207069185 0 2 3 7 6 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 149161617928705 0 2 3 5 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e44 G with r5_8|b5_8
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167608501665825 0 1 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 3604929380385 0 1 10 9 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 113286897283105 0 1 3 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 140761805304865 0 1 3 2 8 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 151069686510625 0 1 3 2 8 9 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                    · exact Or.inr (fast10 97484855845120 2 3 5 4 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                · exact Or.inr (fast10 108852817664545 0 1 10 7 6 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 113905221579265 0 2 3 5 4 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
      · rcases e33 G with r3_9|b3_9
        · rcases e40 G with r4_10|b4_10
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 132216276997665 0 1 5 9 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
            · rcases e3 G with r0_5|b0_5
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 5787058962465 0 1 8 9 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e41 G with r4_11|b4_11
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 76416067794465 0 1 4 11 10 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 550923105825 0 1 4 7 6 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 76278628841505 0 1 4 11 10 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_0 G r0_5))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 7113633103905 0 1 4 7 6 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 92874382467105 0 1 4 10 11 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167608501665825 0 1 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 148847805530145 0 1 4 6 7 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                        · rcases e7 G with r0_9|b0_9
                                          · rcases e10 G with r1_2|b1_2
                                            · exact Or.inl (fast9 345587073825 0 1 2 3 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                            · rcases e59 G with r9_11|b9_11
                                              · rcases e43 G with r5_7|b5_7
                                                · exact Or.inl (fast9 92773568151585 0 1 4 10 11 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                                · exact Or.inr (fast10 185852954175265 0 1 6 7 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 97202240242465 0 1 2 3 11 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 132667301450785 0 1 6 2 3 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 150932180465185 0 1 6 9 8 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 113905267397665 0 1 6 2 3 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                            · exact Or.inr (fast10 94589197261345 0 1 6 7 11 10 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 75869046011425 0 1 6 11 10 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_0 G b0_7))
                  · exact Or.inr (fast10 111051807365665 0 1 6 7 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 94589199357985 0 1 6 7 11 10 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
          · exact Or.inr (fast10 94559132949025 0 1 6 7 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 95138944686625 0 1 6 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
  · rcases e43 G with r5_7|b5_7
    · rcases e41 G with r4_11|b4_11
      · rcases e46 G with r5_10|b5_10
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 148868938924065 0 1 5 7 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
          · rcases e38 G with r4_8|b4_8
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 6960153034785 0 1 4 8 9 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_10 (r10_5 G r5_10) r5_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e40 G with r4_10|b4_10
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167608219533345 0 1 4 6 7 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 9304060526625 0 1 5 7 6 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_0 G r0_4))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 92567155310625 0 1 9 10 11 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 550917203745 0 1 5 7 6 3 2 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_0 G r0_4))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 516557440545 0 1 5 7 6 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                · exact Or.inr (fast10 92374703306785 0 1 8 10 11 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 140753216361505 0 1 8 2 3 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 141028093879585 0 1 8 9 2 3 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 175937050596385 0 1 8 2 3 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 167138826867745 0 1 8 2 3 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
            · exact Or.inr (fast10 148462679437825 0 2 3 5 4 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 148449796314145 0 1 8 2 3 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 140753215378465 0 1 8 2 3 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 92373849774625 0 1 8 10 11 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_572 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) (b0_7 : G.blue 0 7) (r4_9 : G.red 4 9) (b2_8 : G.blue 2 8) (r1_4 : G.red 1 4) (b6_11 : G.blue 6 11) (_r1_5 : G.red 1 5) (r5_9 : G.red 5 9) (_r0_4 : G.red 0 4) (b9_10 : G.blue 9 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e11 G with r1_3|b1_3
    · rcases e3 G with r0_5|b0_5
      · rcases e23 G with r2_7|b2_7
        · exact Or.inl (fast9 551208563745 0 1 3 2 7 6 4 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_5 G r5_9) (r5_0 G r0_5))
        · rcases e41 G with r4_11|b4_11
          · rcases e44 G with r5_8|b5_8
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 111085044053025 0 1 3 2 10 11 4 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_5 G r5_8) (r5_0 G r0_5))
              · rcases e54 G with r7_10|b7_10
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 75902399741985 0 1 4 11 10 7 6 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_0 G r0_5))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 148641932378145 0 1 9 4 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                    · exact Or.inr (fast10 95076235620865 0 2 3 5 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · rcases e37 G with r4_7|b4_7
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 579914314785 0 1 3 2 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 88540760650785 0 1 3 2 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 111630571733025 0 1 4 6 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57754518945825 0 1 11 10 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 581239713825 0 1 3 6 7 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                              · exact Or.inr (fast10 59737240536865 0 1 11 8 9 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 88540760650785 0 1 3 2 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 581239713825 0 1 3 6 7 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 167422126924560 1 3 2 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_1 G r1_11))
                                · rcases e20 G with r2_4|b2_4
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 92938807160865 0 1 3 10 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                    · rcases e14 G with r1_6|b1_6
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 580988055585 0 1 3 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                        · rcases e16 G with r1_8|b1_8
                                          · rcases e46 G with r5_10|b5_10
                                            · exact Or.inl (fast9 167559566730000 1 3 2 4 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_1 G r1_11))
                                            · rcases e52 G with r7_8|b7_8
                                              · exact Or.inl (fast9 36349228065 0 1 3 2 4 6 7 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_0 G r0_5))
                                              · rcases e18 G with r1_10|b1_10
                                                · rcases e53 G with r7_9|b7_9
                                                  · exact Or.inl (fast9 551745303585 0 1 3 2 4 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                                  · rcases e47 G with r5_11|b5_11
                                                    · exact Or.inl (fast9 151066892313360 1 3 2 4 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_1 G r1_10))
                                                    · rcases e28 G with r3_4|b3_4
                                                      · rcases e6 G with r0_8|b0_8
                                                        · rcases e21 G with r2_5|b2_5
                                                          · exact Or.inl (fast9 588468475425 0 1 6 4 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                                                          · rcases e10 G with r1_2|b1_2
                                                            · rcases e35 G with r3_11|b3_11
                                                              · exact Or.inl (fast9 88549348492065 0 1 2 3 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                                              · rcases e15 G with r1_7|b1_7
                                                                · rcases e49 G with r6_9|b6_9
                                                                  · exact Or.inl (fast9 515506520865 0 1 2 3 4 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                                                  · exact Or.inr (fast10 95140660130305 0 2 3 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                                                · exact Or.inr (fast10 113903405128225 0 1 7 6 3 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                                            · exact Or.inr (fast10 113905222304545 0 1 2 3 5 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                                        · exact Or.inr (fast10 111714368500225 0 2 3 5 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                                      · exact Or.inr (fast10 113905222562305 0 2 3 4 5 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 74258457847585 0 1 10 11 6 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 167416332051745 0 1 8 9 2 3 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 167635308266785 0 1 6 3 2 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 132668942598400 2 4 5 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                              · exact Or.inr (fast10 57546807215905 0 1 11 10 9 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e59 G with r9_11|b9_11
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 106069646180385 0 1 6 7 4 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                            · exact Or.inr (fast10 167128508879905 0 1 6 2 3 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                          · exact Or.inr (fast10 146898454585600 2 3 5 4 10 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                  · exact Or.inr (fast10 132604266553600 2 3 5 4 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
            · exact Or.inr (fast10 148870701003265 0 2 3 5 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
          · rcases e48 G with r6_8|b6_8
            · rcases e54 G with r7_10|b7_10
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167424100073505 0 1 4 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e42 G with r5_6|b5_6
                  · rcases e16 G with r1_8|b1_8
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 130293546811425 0 1 4 6 7 10 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_0 G r0_5))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 94577202757665 0 1 4 8 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 3879522926625 0 1 10 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · exact Or.inr (fast10 109212437289505 0 1 10 8 9 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 140753215378465 0 1 8 2 3 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 111341281411585 0 2 8 9 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 97420431335680 2 3 5 4 11 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
            · exact Or.inr (fast10 113286897283585 0 2 3 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 148870698906625 0 5 3 2 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 148870696809505 0 1 3 2 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
  · exact Or.inr (fast10 167635262452225 0 2 3 5 4 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))

theorem b910_573 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (r9_10 : G.red 9 10) (b5_8 : G.blue 5 8) (b6_8 : G.blue 6 8) (r3_4 : G.red 3 4) (b2_8 : G.blue 2 8) (r0_8 : G.red 0 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · exact Or.inl (fast9 113839450570785 0 1 4 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
  · rcases e13 G with r1_5|b1_5
    · exact Or.inl (fast9 113839453519905 0 1 5 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
    · rcases e34 G with r3_10|b3_10
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 113838158794785 0 1 6 4 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 113839452667905 0 5 4 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
          · rcases e27 G with r2_11|b2_11
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 113838913504545 0 1 7 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 113838141949185 0 6 4 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 167608501674240 2 3 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 113838112714785 0 1 3 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                      · exact Or.inr (fast10 95140407672865 0 1 5 4 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 582410908225 0 2 3 1 4 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 113839517671425 0 3 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (fast10 76373119542145 0 3 2 11 10 8 9 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_4 (b4_5 G) (b5_0 G b0_5))
      · rcases e5 G with r0_7|b0_7
        · exact Or.inl (fast9 113838695665665 0 7 6 4 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
        · rcases e51 G with r6_11|b6_11
          · rcases e22 G with r2_6|b2_6
            · rcases e59 G with r9_11|b9_11
              · rcases e47 G with r5_11|b5_11
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 123733719466785 0 1 2 3 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 123735407473665 0 4 3 2 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 96072131354880 2 3 4 5 11 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_9 G r9_11) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6))
                      · exact Or.inr (fast10 5533656040225 0 1 2 3 10 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 75903500576545 0 1 5 11 10 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 132375191460385 0 1 4 5 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 6621384374305 0 1 4 5 8 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 131962975263265 0 1 4 5 8 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_6 G b6_8) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))

theorem b910_574 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (r9_10 : G.red 9 10) (b5_8 : G.blue 5 8) (b6_8 : G.blue 6 8) (r3_4 : G.red 3 4) (b2_8 : G.blue 2 8) (_b0_8 : G.blue 0 8) (r1_8 : G.red 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · exact Or.inl (fast9 111338446221345 0 1 8 9 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
  · rcases e43 G with r5_7|b5_7
    · rcases e14 G with r1_6|b1_6
      · exact Or.inl (fast9 113838146146320 1 6 4 5 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
      · rcases e47 G with r5_11|b5_11
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 111338588762145 0 1 8 9 10 11 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) r3_4 r4_6 (r6_0 G r0_6))
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 113838113698320 1 2 3 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 111338445115425 0 1 8 9 10 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
              · rcases e53 G with r7_9|b7_9
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 167608501674240 2 3 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 113838650568720 1 7 3 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_3 G r3_7) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                    · exact Or.inr (fast10 76375692157825 0 3 2 11 10 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 517100675905 0 3 2 1 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
        · rcases e53 G with r7_9|b7_9
          · rcases e34 G with r3_10|b3_10
            · rcases e30 G with r3_6|b3_6
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 289232412705 0 1 8 9 7 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 289263869985 0 1 8 9 7 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 113839452468240 1 5 3 2 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 113839450502160 1 4 3 2 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 289245990945 0 1 8 9 7 5 4 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_0 G r0_3))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 167608501674240 2 3 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                            · exact Or.inr (fast10 76373119542145 0 3 2 11 10 8 9 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 148460973720865 0 1 6 7 2 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 148459899995425 0 1 6 3 2 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 148451310069025 0 1 6 8 2 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 148804571103265 0 1 6 7 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
    · rcases e11 G with r1_3|b1_3
      · exact Or.inl (fast9 113839517671440 1 3 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
      · exact Or.inr (fast10 371642217025 0 2 3 1 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))

theorem b910_575 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (r9_10 : G.red 9 10) (b5_8 : G.blue 5 8) (b6_8 : G.blue 6 8) (r3_4 : G.red 3 4) (b2_8 : G.blue 2 8) (b0_8 : G.blue 0 8) (b1_8 : G.blue 1 8) (r5_7 : G.red 5 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · exact Or.inl (fast9 167633448407040 3 5 7 6 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11))
  · rcases e47 G with r5_11|b5_11
    · rcases e32 G with r3_8|b3_8
      · exact Or.inl (fast9 113839237632000 3 4 6 7 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8))
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 132561286406400 2 3 4 6 7 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 148868995092480 3 4 6 7 8 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5))
          · rcases e9 G with r0_11|b0_11
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 158331662844705 0 1 2 3 4 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
              · rcases e34 G with r3_10|b3_10
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 167127433900065 0 1 6 4 5 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 161630479859745 0 1 10 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 148435488694305 0 1 4 6 7 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 167608501674240 2 3 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 167608215363585 0 5 4 6 7 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 148847805538560 2 3 4 6 7 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e37 G with r4_7|b4_7
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 95041337114625 0 5 4 3 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 517984183585 0 1 4 5 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 662555690785 0 1 6 7 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 113294950204705 0 1 4 5 2 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_0 G b0_8))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 167127179028225 0 5 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e41 G with r4_11|b4_11
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 57176879419425 0 1 11 10 3 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 167126642292225 0 5 7 6 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 186114663450640 1 6 7 9 8 5 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_1 G b1_11))
                                · exact Or.inr (fast10 150655698668065 0 1 6 7 8 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                              · exact Or.inr (fast10 150656300288545 0 1 4 5 8 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 63223902839040 2 3 11 5 4 6 7 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_2 G r2_10))
                        · exact Or.inr (fast10 379092301345 0 1 6 7 9 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e51 G with r6_11|b6_11
                          · rcases e53 G with r7_9|b7_9
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 167608501674240 2 3 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 167608419889185 0 1 3 4 5 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e37 G with r4_7|b4_7
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 167127213883425 0 1 5 3 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e54 G with r7_10|b7_10
                                        · rcases e50 G with r6_10|b6_10
                                          · rcases e57 G with r8_11|b8_11
                                            · exact Or.inl (fast9 165443301150720 3 4 5 7 6 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_3 G r3_11))
                                            · rcases e18 G with r1_10|b1_10
                                              · exact Or.inl (fast9 161630229184545 0 1 10 3 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                              · rcases e23 G with r2_7|b2_7
                                                · exact Or.inl (fast9 113801956696320 2 3 5 4 6 11 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_2 G r2_7))
                                                · exact Or.inr (fast10 129777866966305 0 1 6 7 2 10 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 75902652842785 0 1 2 11 10 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 75902401184545 0 1 2 11 10 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 75894348120865 0 1 2 11 10 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 131964005320225 0 1 6 7 8 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 379092301345 0 1 6 7 9 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 92395327259425 0 1 2 10 11 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 148456679736865 0 1 6 7 8 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · rcases e13 G with r1_5|b1_5
                  · rcases e5 G with r0_7|b0_7
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 167127498903585 0 1 5 4 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e12 G with r1_4|b1_4
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 129744796599585 0 1 4 3 2 10 11 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_0 G r0_7))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 167608418783265 0 1 4 5 3 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 123147856860705 0 1 4 5 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                · exact Or.inr (fast10 129992637847585 0 1 9 7 6 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 111714364310305 0 1 2 3 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 8819300342305 0 1 4 5 8 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 167127498903585 0 1 5 4 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 158331942880545 0 1 5 3 2 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 8811817825825 0 1 8 5 4 2 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 131965705929505 0 1 2 3 8 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e51 G with r6_11|b6_11
                      · rcases e4 G with r0_6|b0_6
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 73669585293345 0 1 10 11 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 167607648272385 0 6 7 3 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 167127686660865 0 6 2 3 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 8819551017505 0 1 5 4 8 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 11293199407120 1 5 4 9 8 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_1 G b1_10))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 130088523014400 2 3 5 4 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                            · exact Or.inr (fast10 380544251425 0 1 5 4 9 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 6621131733025 0 1 5 4 8 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 131962974280225 0 1 5 4 8 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 95219428390945 0 1 5 4 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e22 G with r2_6|b2_6
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 95041339203840 2 3 4 5 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                · rcases e14 G with r1_6|b1_6
                  · rcases e40 G with r4_10|b4_10
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150633151091745 0 1 6 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 9414625416225 0 1 6 2 3 5 4 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_0 G r0_9))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 131941452567585 0 1 6 2 3 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 167127149921040 1 6 2 3 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 148435199496225 0 1 6 7 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                · exact Or.inr (fast10 57747815049505 0 1 11 10 8 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 242507994145 0 1 9 2 3 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 186049401213985 0 1 9 2 3 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186196546319905 0 1 6 7 9 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e54 G with r7_10|b7_10
                · rcases e11 G with r1_3|b1_3
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 148435773960225 0 1 3 4 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 92361533629200 1 3 2 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 98408023138560 2 3 4 5 11 7 6 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 r9_10 (r10_2 G r2_10))
                          · exact Or.inr (fast10 378840643105 0 1 7 6 9 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e14 G with r1_6|b1_6
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 130088271355920 1 3 5 4 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                            · exact Or.inr (fast10 186049398863905 0 1 9 4 5 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e53 G with r7_9|b7_9
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 76280636186880 2 3 5 11 10 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                                · exact Or.inr (fast10 185840070756385 0 1 6 7 8 5 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 379092301345 0 1 6 7 9 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 148459900982305 0 1 6 2 3 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 185832082573345 0 1 8 5 4 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e40 G with r4_10|b4_10
                      · rcases e3 G with r0_5|b0_5
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 8798082515745 0 1 2 3 4 6 7 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_0 G r0_5))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 148435203674145 0 1 6 7 3 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 r4_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 63223902839040 2 3 11 5 4 6 7 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_2 G r2_10))
                                · exact Or.inr (fast10 186334555681825 0 1 3 2 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 131942814277665 0 1 4 6 7 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                · exact Or.inr (fast10 185840672376865 0 1 4 5 8 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e5 G with r0_7|b0_7
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 148436492305185 0 1 2 3 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e26 G with r2_10|b2_10
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 129744796599585 0 1 4 3 2 10 11 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_0 G r0_7))
                                  · exact Or.inr (fast10 186332863485505 0 5 4 1 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186178244671585 0 5 4 8 9 1 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 363614926945 0 5 4 8 9 1 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 185853519803425 0 1 3 2 6 7 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 185849224901665 0 1 3 2 6 7 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_4 G b4_8) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185849232765985 0 1 3 2 6 7 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_5 G b5_8) b5_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186051658273825 0 1 9 2 3 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e50 G with r6_10|b6_10
      · rcases e23 G with r2_7|b2_7
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 5787846385920 2 3 8 9 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7))
          · rcases e39 G with r4_9|b4_9
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 113548600746240 2 3 4 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7))
              · rcases e15 G with r1_7|b1_7
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 148436590866960 1 2 3 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 9896550945825 0 1 7 2 3 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_0 G r0_10))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 148434980278305 0 1 7 5 4 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                      · exact Or.inr (fast10 169694166721345 0 3 2 1 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 130088271356160 2 3 5 4 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 9897622328865 0 1 4 5 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                      · exact Or.inr (fast10 75894910777360 1 4 5 11 10 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
                    · exact Or.inr (fast10 169355736278305 0 1 7 6 2 3 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_5 G b5_8) b5_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 113490221373985 0 1 9 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · rcases e12 G with r1_4|b1_4
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 115450738593825 0 1 4 5 3 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 148435517018145 0 1 4 5 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
              · exact Or.inr (fast10 169351726965505 0 3 2 7 6 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 94590619290145 0 1 4 5 11 10 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
      · rcases e23 G with r2_7|b2_7
        · rcases e20 G with r2_4|b2_4
          · rcases e30 G with r3_6|b3_6
            · rcases e5 G with r0_7|b0_7
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 73669703849505 0 1 10 11 3 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                · rcases e33 G with r3_9|b3_9
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 92566904643840 2 3 9 10 11 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6))
                    · exact Or.inr (fast10 132164891249185 0 1 9 8 4 5 11 10 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_0 G b0_2))
                  · exact Or.inr (fast10 74247105321505 0 1 10 11 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 132167575601185 0 1 9 8 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 113262722325025 0 1 8 4 5 11 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 129965803244065 0 1 9 8 6 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
        · exact Or.inr (fast10 113265138207265 0 1 8 4 5 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))

theorem b910_576 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (r9_10 : G.red 9 10) (b5_8 : G.blue 5 8) (b6_8 : G.blue 6 8) (r3_4 : G.red 3 4) (b2_8 : G.blue 2 8) (b0_8 : G.blue 0 8) (b1_8 : G.blue 1 8) (b5_7 : G.blue 5 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · rcases e40 G with r4_10|b4_10
    · rcases e52 G with r7_8|b7_8
      · exact Or.inl (fast9 167633983054080 2 3 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
      · rcases e2 G with r0_4|b0_4
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 131942520018465 0 1 6 7 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
          · rcases e47 G with r5_11|b5_11
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 105555135382305 0 1 2 3 5 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 164117260673280 2 3 8 9 10 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 73669292942625 0 1 10 11 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e39 G with r4_9|b4_9
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 165272609890560 2 3 5 4 9 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 r9_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 167633446314240 2 3 7 6 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
                          · exact Or.inr (fast10 3334310697505 0 1 10 6 7 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 516525824545 0 1 6 7 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 131981179750945 0 1 6 7 5 4 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_0 G b0_2))
            · rcases e34 G with r3_10|b3_10
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 108853665023265 0 1 10 3 2 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 164117260673280 2 3 8 9 10 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                  · exact Or.inr (fast10 113285186755105 0 1 6 7 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 113293776685345 0 1 6 7 5 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_0 G b0_8))
        · rcases e11 G with r1_3|b1_3
          · rcases e50 G with r6_10|b6_10
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 87962668250145 0 1 3 2 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · rcases e59 G with r9_11|b9_11
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 97377226601505 0 1 3 2 11 7 6 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_9 G r9_10) (r9_0 G r0_9))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 165289786548480 2 3 4 8 9 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 164117260673280 2 3 8 9 10 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 129057479205120 2 3 5 4 10 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_9 G r9_10) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                          · exact Or.inr (fast10 225613338145 0 1 9 8 3 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 129057479205120 2 3 5 4 10 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_9 G r9_10) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                        · exact Or.inr (fast10 111276318525985 0 1 9 8 10 11 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                · exact Or.inr (fast10 76100505567265 0 1 9 11 10 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
            · rcases e19 G with r1_11|b1_11
              · rcases e26 G with r2_10|b2_10
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 133592360689920 2 3 5 4 6 7 11 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) r9_10 (r10_2 G r2_10))
                  · exact Or.inr (fast10 94848037814305 0 1 8 9 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 6822683084065 0 1 9 8 2 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 130404957945985 0 4 5 7 6 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11) b1_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 371642217025 0 2 3 1 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
    · rcases e22 G with r2_6|b2_6
      · rcases e9 G with r0_11|b0_11
        · rcases e34 G with r3_10|b3_10
          · rcases e13 G with r1_5|b1_5
            · exact Or.inl (fast9 158331942753825 0 1 5 4 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 130105448014080 2 3 4 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
              · rcases e19 G with r1_11|b1_11
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 52778296169505 0 1 11 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 133592360689920 2 3 5 4 6 7 11 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) r9_10 (r10_2 G r2_10))
                      · exact Or.inr (fast10 76117716631585 0 1 9 11 10 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 10120645315105 0 1 9 8 6 7 5 4 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (fast10 57215279237665 0 1 11 10 4 5 7 6 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_0 G b0_2))
          · exact Or.inr (fast10 8810393999905 0 1 8 6 7 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 186042505756705 0 1 9 8 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 5723202652705 0 1 9 8 10 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
  · rcases e12 G with r1_4|b1_4
    · rcases e46 G with r5_10|b5_10
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 113251115569185 0 1 4 6 7 11 10 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_0 G r0_3))
        · rcases e14 G with r1_6|b1_6
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 113250830733345 0 1 6 7 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
            · exact Or.inr (fast10 75894347145985 0 3 2 11 10 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 148460968913185 0 1 6 7 5 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 167350807562785 0 1 9 8 6 7 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
    · exact Or.inr (fast10 167157279427105 0 1 4 5 7 6 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))

theorem b910_577 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (r9_10 : G.red 9 10) (b5_8 : G.blue 5 8) (b6_8 : G.blue 6 8) (b3_4 : G.blue 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · rcases e53 G with r7_9|b7_9
    · rcases e24 G with r2_8|b2_8
      · exact Or.inl (fast9 53366952894720 2 3 11 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
      · rcases e9 G with r0_11|b0_11
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 158618888896545 0 1 8 9 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 158331944977185 0 1 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
            · rcases e5 G with r0_7|b0_7
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 167633114968065 0 7 3 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 113838700888065 0 7 6 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 113839519764480 3 5 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 132561568538880 2 3 5 4 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 161630193549345 0 1 10 5 4 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_0 G r0_11))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 167608501674240 2 3 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 129744843866145 0 1 6 4 5 10 11 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_0 G r0_7))
                              · rcases e43 G with r5_7|b5_7
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 167633985146880 3 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11))
                                    · exact Or.inr (fast10 169342815074320 1 6 7 8 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                                  · exact Or.inr (fast10 150677167105825 0 1 6 7 4 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                · exact Or.inr (fast10 662554703905 0 1 6 7 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 167608501674240 2 3 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 113801925230625 0 1 6 4 5 11 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_0 G r0_7))
                        · rcases e54 G with r7_10|b7_10
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 167608501673985 0 3 5 4 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 148451306613025 0 1 6 8 4 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 7741836182305 0 1 2 3 4 5 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_0 G b0_8))
              · rcases e50 G with r6_10|b6_10
                · rcases e45 G with r5_9|b5_9
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 132561568538880 2 3 5 4 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                    · exact Or.inr (fast10 243361272865 0 1 9 2 3 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 518238061345 0 1 2 3 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 8828999779105 0 1 2 3 4 5 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 63223902839040 2 3 11 5 4 6 7 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 r9_10 (r10_2 G r2_10))
          · exact Or.inr (fast10 186040809060385 0 1 9 8 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 233093765665 0 1 9 7 6 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_578 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (r5_11 : G.red 5 11) (r1_2 : G.red 1 2) (b0_10 : G.blue 0 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · exact Or.inl (fast9 150635077251600 1 2 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
  · rcases e2 G with r0_4|b0_4
    · exact Or.inl (fast9 105555135382305 0 1 2 3 5 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 105554617320225 0 1 2 3 7 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
      · rcases e44 G with r5_8|b5_8
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 106207300829985 0 1 2 3 7 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 40106410785 0 1 2 3 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
            · rcases e27 G with r2_11|b2_11
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 53430558531840 2 3 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 87963487126305 0 1 2 3 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 87962668253985 0 1 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 158365199512080 1 2 3 7 6 4 5 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_11 (r11_1 G r1_11))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e20 G with r2_4|b2_4
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 158846768390400 2 3 5 4 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_2 G r2_11))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 123515550900480 2 3 7 6 9 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                · rcases e13 G with r1_5|b1_5
                                  · exact Or.inl (fast9 92360714760720 1 2 3 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                                  · exact Or.inr (fast10 95140659200065 0 4 5 1 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 158555283267840 2 3 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                              · exact Or.inr (fast10 57608407447585 0 1 11 10 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 158692720124160 2 3 5 8 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 158846768390400 2 3 5 4 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_2 G r2_11))
                              · rcases e42 G with r5_6|b5_6
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 140778127307280 1 2 3 5 4 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_1 G r1_8))
                                  · exact Or.inr (fast10 92938808406625 0 2 3 10 11 1 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 3713695958305 0 1 10 3 2 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 158555283267840 2 3 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 94560554791440 1 2 3 5 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_1 G r1_7))
                          · exact Or.inr (fast10 113548634108545 0 2 3 9 8 11 10 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10) b1_7 (b7_6 G) (b6_0 G b0_6))
                        · rcases e43 G with r5_7|b5_7
                          · rcases e42 G with r5_6|b5_6
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 87962668253985 0 1 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · rcases e30 G with r3_6|b3_6
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 111051907019280 1 2 3 7 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_1 G r1_6))
                                    · exact Or.inr (fast10 113548885766785 0 2 3 9 8 11 10 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10) b1_6 (b6_7 G) (b7_0 G b0_7))
                                  · rcases e21 G with r2_5|b2_5
                                    · rcases e22 G with r2_6|b2_6
                                      · rcases e28 G with r3_4|b3_4
                                        · rcases e9 G with r0_11|b0_11
                                          · exact Or.inl (fast9 158331945960225 0 1 2 3 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                          · rcases e20 G with r2_4|b2_4
                                            · rcases e59 G with r9_11|b9_11
                                              · exact Or.inl (fast9 123581396885760 2 3 4 5 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                                              · rcases e1 G with r0_3|b0_3
                                                · exact Or.inl (fast9 140739473609505 0 1 2 4 5 6 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                                · rcases e49 G with r6_9|b6_9
                                                  · exact Or.inl (fast9 158765735420160 2 3 4 5 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_2 G r2_11))
                                                  · rcases e16 G with r1_8|b1_8
                                                    · exact Or.inl (fast9 70408850584080 1 2 3 11 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_1 G r1_8))
                                                    · exact Or.inr (fast10 76430671128865 0 1 8 11 10 7 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 74101081864225 0 1 10 11 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 74101081868065 0 1 10 11 8 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 9004242257185 0 1 9 3 2 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 9004841911585 0 1 9 3 2 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 74103906141985 0 1 10 11 8 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 94784182485025 0 1 9 8 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 94783930826785 0 1 9 8 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e53 G with r7_9|b7_9
                · rcases e28 G with r3_4|b3_4
                  · rcases e30 G with r3_6|b3_6
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 158331944977185 0 1 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 151068768149760 2 3 4 5 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_2 G r2_10))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 140739477848865 0 1 2 3 4 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 53147157930240 2 3 11 7 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e37 G with r4_7|b4_7
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 582310244880 1 2 3 6 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_1 G r1_7))
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e32 G with r3_8|b3_8
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 167488276008960 3 4 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11))
                                        · rcases e34 G with r3_10|b3_10
                                          · exact Or.inl (fast9 151003591741440 3 4 6 7 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_3 G r3_10))
                                          · exact Or.inr (fast10 186033656334145 0 8 9 1 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186398158120225 0 1 7 6 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 7177773843745 0 1 7 6 2 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 5723172439585 0 1 9 8 10 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 5723171456545 0 1 9 8 10 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 582243140385 0 1 2 3 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                      · exact Or.inr (fast10 111276848088865 0 1 9 8 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 87962668253985 0 1 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 111274023814945 0 1 9 8 10 11 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                · rcases e30 G with r3_6|b3_6
                  · rcases e28 G with r3_4|b3_4
                    · rcases e33 G with r3_9|b3_9
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 105778473672960 2 3 9 8 5 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e43 G with r5_7|b5_7
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 140739477848865 0 1 2 3 4 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
                              · exact Or.inr (fast10 95140406559745 0 5 4 2 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 92567727703585 0 1 9 10 11 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 169532113487905 0 1 9 7 6 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e52 G with r7_8|b7_8
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 129783179784720 1 2 3 4 5 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_1 G r1_8))
                            · exact Or.inr (fast10 92924201170465 0 1 8 10 11 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 113492799538465 0 1 9 3 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 92911319545345 0 4 5 10 11 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 95140404409345 0 4 3 2 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 150883358762785 0 1 9 7 6 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · rcases e59 G with r9_11|b9_11
          · rcases e23 G with r2_7|b2_7
            · rcases e37 G with r4_7|b4_7
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 123734793192225 0 1 2 7 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 141357848347425 0 1 2 3 5 4 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_9 G r9_11) (r9_0 G r0_9))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 123735327978000 1 2 3 5 4 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 158331944977185 0 1 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 123735410745600 2 3 5 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 141246797717760 2 3 5 4 6 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_2 G r2_7))
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 131943884993040 1 2 3 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 132356183957760 2 3 6 4 5 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
                                  · exact Or.inr (fast10 186115800825985 0 4 5 9 8 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7) b1_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 87963487126305 0 1 2 3 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                · exact Or.inr (fast10 186324858455425 0 7 6 3 2 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 225613341985 0 1 9 8 2 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 88251249926400 2 3 8 9 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e19 G with r1_11|b1_11
                              · rcases e14 G with r1_6|b1_6
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 158910653018640 1 2 3 7 6 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) r9_11 (r11_1 G r1_11))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 87962668253985 0 1 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 73669584310800 1 2 10 11 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_1 G r1_6))
                                      · rcases e45 G with r5_9|b5_9
                                        · exact Or.inl (fast9 158880595587600 1 2 3 7 6 4 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_1 G r1_11))
                                        · exact Or.inr (fast10 186049397880865 0 1 9 5 4 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186180507284065 0 2 3 8 9 1 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 132304756290145 0 2 3 8 9 1 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 186043068339745 0 1 9 8 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 158331944977185 0 1 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                · exact Or.inr (fast10 186325115601025 0 6 7 4 5 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e28 G with r3_4|b3_4
              · rcases e32 G with r3_8|b3_8
                · rcases e20 G with r2_4|b2_4
                  · rcases e51 G with r6_11|b6_11
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 141357943702305 0 1 2 3 4 6 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_0 G r0_9))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 123733719466785 0 1 2 3 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 123147859084065 0 1 2 3 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 88250430071040 2 3 8 9 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4))
                              · rcases e27 G with r2_11|b2_11
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 105555386733345 0 1 2 4 5 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 3597158885665 0 1 10 9 8 5 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 169550113933345 0 1 9 8 5 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 6960434018305 0 4 5 8 9 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 95074278572545 0 2 7 6 11 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 3597478070305 0 1 10 9 8 5 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e51 G with r6_11|b6_11
                  · rcases e42 G with r5_6|b5_6
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 158331945960225 0 1 2 3 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 186325110117505 0 6 7 2 3 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 225361679905 0 1 9 8 3 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 169550142264865 0 1 9 8 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 225927657505 0 1 9 8 5 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
          · rcases e52 G with r7_8|b7_8
            · rcases e54 G with r7_10|b7_10
              · rcases e28 G with r3_4|b3_4
                · rcases e11 G with r1_3|b1_3
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 654815085345 0 1 2 3 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 123186111136545 0 1 2 3 4 5 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_8 (r8_0 G r0_8))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 140739477848865 0 1 2 3 4 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167127747478305 0 1 2 3 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 94560017682960 1 2 4 5 11 10 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_1 G r1_3))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 73669549658640 1 2 10 11 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_1 G r1_3))
                                · exact Or.inr (fast10 113610646001665 0 4 5 8 9 11 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_0 G b0_6))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 111051806380560 1 2 6 7 10 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_1 G r1_3))
                            · exact Or.inr (fast10 74036821887265 0 1 10 11 9 8 5 4 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 111566080586305 0 2 3 1 10 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 76098238454305 0 1 9 11 10 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · rcases e28 G with r3_4|b3_4
                · rcases e19 G with r1_11|b1_11
                  · rcases e22 G with r2_6|b2_6
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 654815085345 0 1 2 3 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 158348305969680 1 2 3 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_1 G r1_11))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 158774208049680 1 2 3 5 4 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_1 G r1_11))
                          · exact Or.inr (fast10 74045243955745 0 1 10 11 9 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 111567204647425 0 2 6 7 10 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 132304759554145 0 4 5 8 9 1 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 76098238454305 0 1 9 11 10 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · rcases e28 G with r3_4|b3_4
              · rcases e30 G with r3_6|b3_6
                · rcases e13 G with r1_5|b1_5
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 92360714760720 1 2 3 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e19 G with r1_11|b1_11
                        · rcases e20 G with r2_4|b2_4
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 140739995910945 0 1 2 3 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 148435773960720 1 2 3 4 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 588533613345 0 1 2 3 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 289467298320 1 2 8 9 6 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_1 G r1_5))
                                    · exact Or.inr (fast10 76106830604065 0 1 9 11 10 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 74047225987105 0 1 10 11 9 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 3335486063905 0 1 10 3 2 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 92874382914145 0 2 3 10 11 1 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 3334884443425 0 1 10 3 2 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 111568657449025 0 4 5 1 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 76100243855905 0 1 9 11 10 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 76098238454305 0 1 9 11 10 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_579 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (r5_11 : G.red 5 11) (b1_2 : G.blue 1 2) (r1_10 : G.red 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · exact Or.inl (fast9 73669298184225 0 1 10 11 5 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
  · rcases e4 G with r0_6|b0_6
    · exact Or.inl (fast9 73668780122145 0 1 10 11 7 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
    · rcases e32 G with r3_8|b3_8
      · rcases e7 G with r0_9|b0_9
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 74321729974305 0 1 10 11 5 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 74320120737825 0 1 10 11 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 111276605243425 0 1 9 8 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e6 G with r0_8|b0_8
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast9 74255696351265 0 1 10 11 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e43 G with r5_7|b5_7
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 74257417654305 0 1 10 11 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 73707282726945 0 1 10 11 7 5 4 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_0 G r0_8))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 73706025418785 0 1 10 11 6 4 5 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_0 G r0_8))
                    · exact Or.inr (fast10 167568317170465 0 1 2 3 4 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
              · rcases e27 G with r2_11|b2_11
                · rcases e34 G with r3_10|b3_10
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 73706025418785 0 1 10 11 6 4 5 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_0 G r0_8))
                    · exact Or.inr (fast10 111276287721505 0 1 9 8 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 5912467555105 0 1 2 3 10 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 76281211716385 0 1 2 11 10 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 150643667185680 1 8 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
            · rcases e27 G with r2_11|b2_11
              · rcases e43 G with r5_7|b5_7
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 73669549658145 0 1 10 11 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 158619707777280 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 160529576720400 1 10 7 6 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_1 G r1_11))
                        · exact Or.inr (fast10 95137830675265 0 3 2 1 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e20 G with r2_4|b2_4
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 88250713186560 2 3 8 9 11 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                            · exact Or.inr (fast10 132377770730305 0 3 2 1 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 9241063850785 0 1 2 4 5 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 7178309731105 0 1 2 6 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                · rcases e20 G with r2_4|b2_4
                  · rcases e22 G with r2_6|b2_6
                    · rcases e34 G with r3_10|b3_10
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 144038012405025 0 1 10 3 2 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 144038446908705 0 1 10 3 2 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 73669544416545 0 1 10 11 2 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 123435370225920 2 3 8 9 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                              · exact Or.inr (fast10 436384244545 0 3 2 1 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 123435370225920 2 3 8 9 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                        · exact Or.inr (fast10 5912467555105 0 1 2 3 10 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e26 G with r2_10|b2_10
                        · rcases e40 G with r4_10|b4_10
                          · rcases e51 G with r6_11|b6_11
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 3301091791905 0 1 10 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 158618888904960 2 3 8 9 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 158619707777280 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 161628350272545 0 1 10 2 3 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 186334276748065 0 1 2 6 7 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 111340712230945 0 1 8 9 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 9523358532385 0 1 2 6 7 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 5787595965985 0 1 8 9 10 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_2 G b2_10) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 150677458715425 0 1 2 6 7 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e26 G with r2_10|b2_10
                      · rcases e50 G with r6_10|b6_10
                        · rcases e41 G with r4_11|b4_11
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 3300272919585 0 1 10 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 158618888904960 2 3 8 9 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 161628350272545 0 1 10 2 3 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 186334477288225 0 1 2 4 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 111341029752865 0 1 8 9 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 9523676054305 0 1 2 4 5 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 5787913487905 0 1 8 9 10 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_2 G b2_10) b2_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 150677776237345 0 1 2 4 5 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
              · rcases e45 G with r5_9|b5_9
                · rcases e52 G with r7_8|b7_8
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 73669549658145 0 1 10 11 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 150660274417680 1 5 4 6 7 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_1 G r1_10))
                      · exact Or.inr (fast10 76373118559105 0 3 2 11 10 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) (b4_0 G b0_4))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 111639679733760 3 7 6 4 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_3 G r3_8))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 150922840776720 1 3 8 9 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                        · exact Or.inr (fast10 95075979768865 0 1 3 2 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 75911809860385 0 1 2 11 10 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 73669549658145 0 1 10 11 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e53 G with r7_9|b7_9
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 151003536257040 1 5 4 7 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 r7_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_1 G r1_10))
                        · exact Or.inr (fast10 76373118559105 0 3 2 11 10 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) (b4_0 G b0_4))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e43 G with r5_7|b5_7
                          · rcases e12 G with r1_4|b1_4
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 150634224571920 1 4 6 7 3 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_1 G r1_10))
                              · exact Or.inr (fast10 95140407542785 0 4 5 2 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 148803441371425 0 1 4 5 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 76375700538145 0 1 2 11 10 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 76280642536225 0 1 2 11 10 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 76281210733345 0 1 2 11 10 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
      · rcases e21 G with r2_5|b2_5
        · rcases e51 G with r6_11|b6_11
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 73669835968545 0 1 10 11 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 73669017096225 0 1 10 11 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · rcases e40 G with r4_10|b4_10
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 150633752966160 1 7 3 2 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_1 G r1_10))
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 161630362301985 0 1 10 4 5 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 186398124565825 0 6 7 1 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e53 G with r7_9|b7_9
                  · rcases e22 G with r2_6|b2_6
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 105850433184000 2 3 7 9 8 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 73669549266465 0 1 10 11 5 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                          · exact Or.inr (fast10 132310773605185 0 3 2 1 9 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 8133067424545 0 1 2 3 8 9 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 4770251372545 0 5 4 10 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 150634824356880 1 4 5 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
                    · exact Or.inr (fast10 582406595905 0 5 4 1 2 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 150633685743120 1 7 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
            · exact Or.inr (fast10 95074268518945 0 1 7 6 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · rcases e53 G with r7_9|b7_9
          · rcases e50 G with r6_10|b6_10
            · rcases e41 G with r4_11|b4_11
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 74257669619745 0 1 10 11 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e19 G with r1_11|b1_11
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 74287908483105 0 1 10 11 4 5 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_7 r7_9 (r9_0 G r0_9))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 150848921882640 1 8 9 7 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 160529828378640 1 10 6 7 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_1 G r1_11))
                          · exact Or.inr (fast10 225929877025 0 1 9 8 3 2 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 144037440294945 0 1 10 6 7 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_0 G r0_3))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 160529829618960 1 10 6 7 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_1 G r1_11))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 160899196780560 1 10 6 7 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_1 G r1_11))
                                · exact Or.inr (fast10 92599505024545 0 1 9 10 11 2 3 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 92374453192225 0 1 8 10 11 2 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) b2_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 57543981955105 0 1 11 10 9 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
              · rcases e23 G with r2_7|b2_7
                · rcases e52 G with r7_8|b7_8
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 74257568650785 0 1 10 11 3 2 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 92608092608545 0 1 9 10 11 4 5 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 113286645613345 0 1 2 5 4 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 92567726589985 0 1 9 10 11 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) b2_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 73669835968545 0 1 10 11 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
              · exact Or.inr (fast10 9305737810945 0 4 5 2 3 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
          · rcases e41 G with r4_11|b4_11
            · rcases e14 G with r1_6|b1_6
              · rcases e27 G with r2_11|b2_11
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 115449567659280 1 6 7 3 2 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_1 G r1_10))
                  · exact Or.inr (fast10 7179478565665 0 1 2 5 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 95140407542785 0 4 5 2 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 370501384225 0 1 6 7 9 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 113802041688865 0 1 2 5 4 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))

theorem b910_580 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (r5_11 : G.red 5 11) (b1_2 : G.blue 1 2) (b1_10 : G.blue 1 10) (r2_8 : G.red 2 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · exact Or.inl (fast9 70958601150720 2 3 5 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_2 G r2_8))
  · rcases e49 G with r6_9|b6_9
    · exact Or.inl (fast9 70958083088640 2 3 7 11 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_2 G r2_8))
    · rcases e59 G with r9_11|b9_11
      · exact Or.inl (fast9 123735410745600 2 3 5 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
      · rcases e3 G with r0_5|b0_5
        · rcases e30 G with r3_6|b3_6
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 140752362427425 0 1 8 2 3 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 654246635265 0 5 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e34 G with r3_10|b3_10
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 106143461679360 2 3 6 4 5 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_2 G r2_8))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 73707385463040 2 3 10 11 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_2 G r2_8))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e20 G with r2_4|b2_4
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 140738370565665 0 1 7 6 4 2 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_0 G r0_5))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 148434129806625 0 1 6 4 2 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 105593182582785 0 5 4 6 7 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_0 G r0_8))
                                  · rcases e40 G with r4_10|b4_10
                                    · rcases e45 G with r5_9|b5_9
                                      · exact Or.inl (fast9 167349108303105 0 5 9 8 2 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 140739477845025 0 1 3 2 4 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 167127179028225 0 5 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                          · exact Or.inr (fast10 111574670390305 0 1 3 2 10 11 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) b5_8 (b8_0 G b0_8))
                                    · exact Or.inr (fast10 113637378752545 0 1 6 7 9 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 379088968225 0 1 6 7 9 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 186196302364705 0 1 7 6 9 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 148434951954465 0 1 7 6 4 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e54 G with r7_10|b7_10
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 148435773960225 0 1 3 4 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                · exact Or.inr (fast10 167843033592865 0 1 3 2 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                              · exact Or.inr (fast10 92802172652065 0 1 7 10 11 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                            · exact Or.inr (fast10 88404193249825 0 1 7 6 11 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                      · exact Or.inr (fast10 167843033596705 0 1 2 3 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                · rcases e15 G with r1_7|b1_7
                  · rcases e44 G with r5_8|b5_8
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 87996171839265 0 1 7 6 11 3 2 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_0 G r0_5))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 18112603425 0 1 7 8 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 111778788819745 0 1 2 3 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 132366601656865 0 1 8 5 4 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e57 G with r8_11|b8_11
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 148473603498240 2 3 7 6 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8))
                        · exact Or.inr (fast10 9140570593825 0 1 7 6 9 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 132311634975265 0 1 7 6 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 9278007450145 0 1 7 6 5 4 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 b9_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · rcases e52 G with r7_8|b7_8
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 57215529918720 2 3 11 10 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_2 G r2_8))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 27188758305 0 1 4 6 7 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_0 G r0_5))
                · exact Or.inr (fast10 6004502927905 0 1 4 5 10 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 76100243855905 0 1 9 11 10 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · rcases e52 G with r7_8|b7_8
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 73708204335360 2 3 10 11 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_2 G r2_8))
            · rcases e37 G with r4_7|b4_7
              · rcases e15 G with r1_7|b1_7
                · rcases e38 G with r4_8|b4_8
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 88614577324065 0 1 7 3 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 75906688753920 2 3 5 11 10 7 6 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_2 G r2_8))
                      · exact Or.inr (fast10 6049053098785 0 1 2 3 10 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 111566081573665 0 1 2 3 10 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 75907225493760 2 3 5 11 10 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_2 G r2_8))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 129783261569280 2 3 5 4 6 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_2 G r2_8))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 71022507598080 2 3 7 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9))
                        · exact Or.inr (fast10 9140573926945 0 1 7 6 9 2 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 9230757632545 0 1 7 6 8 9 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 5912151016225 0 1 2 3 10 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
          · rcases e30 G with r3_6|b3_6
            · rcases e38 G with r4_8|b4_8
              · rcases e34 G with r3_10|b3_10
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 111090175852800 2 6 7 3 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_2 G r2_8))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 92399363170560 2 3 5 10 11 7 6 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_2 G r2_8))
                    · exact Or.inr (fast10 151141318918945 0 1 2 6 7 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 111090209399040 2 3 7 6 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_2 G r2_8))
                  · exact Or.inr (fast10 4979572683265 0 2 3 10 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 74047226970145 0 1 10 11 9 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 581526176545 0 1 2 3 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
end WildCycles.Offset
