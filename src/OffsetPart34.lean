import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_706 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (b0_11 : G.blue 0 11) (r5_8 : G.red 5 8) (b2_4 : G.blue 2 4) (r1_8 : G.red 1 8) (b7_10 : G.blue 7 10) (r1_9 : G.red 1 9) (r5_9 : G.red 5 9) (r0_8 : G.red 0 8) (r5_6 : G.red 5 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · rcases e27 G with r2_11|b2_11
    · rcases e23 G with r2_7|b2_7
      · exact Or.inl (fast9 131981462472225 0 1 5 6 7 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
      · rcases e31 G with r3_7|b3_7
        · exact Or.inl (fast9 131981176231440 1 5 6 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 131980120315425 0 1 5 6 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
          · rcases e46 G with r5_10|b5_10
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 129763851343905 0 1 4 5 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 113288360969505 0 1 4 3 2 11 10 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_0 G r0_8))
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 95146417861665 0 1 3 2 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 131980054451745 0 1 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 131980138317345 0 1 4 5 6 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · exact Or.inr (fast10 185819734554145 0 1 3 5 4 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 76373117444880 1 3 2 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
              · exact Or.inr (fast10 185818916795425 0 1 3 2 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e18 G with r1_10|b1_10
      · rcases e35 G with r3_11|b3_11
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 150634505598480 1 4 5 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 131981462495265 0 1 5 6 7 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 131980120319265 0 1 5 6 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 132254931117345 0 1 5 9 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 131980054455585 0 1 4 5 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 57197816520720 1 3 11 10 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_1 G r1_4))
                      · exact Or.inr (fast10 185819735667745 0 1 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 76454820851745 0 1 3 11 10 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 185819735667745 0 1 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 113474523439360 2 3 9 8 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
        · rcases e51 G with r6_11|b6_11
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 131981496287265 0 1 5 4 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 129766401441825 0 1 4 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
              · rcases e38 G with r4_8|b4_8
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 132256373932065 0 1 5 9 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 131981497270305 0 1 4 5 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e11 G with r1_3|b1_3
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 40105423905 0 1 3 2 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 113289518395425 0 1 3 7 6 11 10 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_0 G r0_8))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 113288444654625 0 1 3 2 6 11 10 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_0 G r0_8))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 111091598426145 0 1 4 5 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 113838196457505 0 1 4 5 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 57546027639040 2 3 11 10 9 8 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6))
                          · exact Or.inr (fast10 186093794701825 0 2 3 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 113838196457505 0 1 4 5 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 186369106588705 0 1 3 2 4 5 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 b7_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186116083167745 0 2 3 9 8 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e52 G with r7_8|b7_8
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 73708205309985 0 1 10 11 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 74051802365985 0 1 10 11 9 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                · rcases e11 G with r1_3|b1_3
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 589860713505 0 1 3 2 7 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 508224414480 1 3 2 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e46 G with r5_10|b5_10
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 5538484073505 0 1 3 2 10 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 74308965629985 0 1 10 11 8 7 6 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_0 G r0_9))
                              · rcases e2 G with r0_4|b0_4
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 8350828986465 0 4 5 6 7 1 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 176511143736865 0 1 7 6 4 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 113548349551105 0 2 3 9 8 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 74308965629985 0 1 10 11 8 7 6 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 96982952976640 2 3 9 8 11 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 167157530895120 1 3 2 5 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                            · exact Or.inr (fast10 57863242749985 0 1 11 10 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 185957174621185 0 9 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e7 G with r0_9|b0_9
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 40924046625 0 1 4 5 2 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 74322099044385 0 1 10 11 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 129743790357025 0 1 3 6 7 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                      · exact Or.inr (fast10 167814942241825 0 1 3 2 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                    · exact Or.inr (fast10 185819735667745 0 1 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e47 G with r5_11|b5_11
              · rcases e14 G with r1_6|b1_6
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 131981214154785 0 1 4 7 6 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 589541955105 0 1 6 7 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 132324777787425 0 1 6 7 9 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 589860713505 0 1 3 2 7 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 111276570181665 0 1 9 8 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 113838113436705 0 1 3 2 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 113284063245345 0 1 3 2 5 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 186398443713025 0 2 3 7 6 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 76310983094785 0 2 3 11 10 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 111327828324865 0 2 3 9 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e39 G with r4_9|b4_9
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 6895980183585 0 1 4 9 8 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_10 (r10_5 G r5_10) r5_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 95146465493025 0 1 6 5 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 186115546427425 0 1 3 9 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 176366540895265 0 1 3 2 4 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 183620746949665 0 1 3 2 4 5 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 129967197856000 2 3 9 8 7 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                · exact Or.inr (fast10 76447783885345 0 1 6 11 10 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 176219951215105 0 2 3 9 8 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
      · rcases e29 G with r3_5|b3_5
        · rcases e48 G with r6_8|b6_8
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 40672384545 0 1 4 5 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_0 G r0_8))
            · rcases e7 G with r0_9|b0_9
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 113902620966945 0 1 4 5 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e52 G with r7_8|b7_8
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 40924042785 0 1 4 5 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 8349420836385 0 1 4 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 632524142625 0 1 8 7 6 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 130395295383585 0 1 4 5 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 654567493665 0 1 4 5 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 111083293704225 0 1 4 5 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e53 G with r7_9|b7_9
                                        · exact Or.inl (fast9 6144072548385 0 1 4 5 10 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_0 G r0_9))
                                        · rcases e3 G with r0_5|b0_5
                                          · rcases e10 G with r1_2|b1_2
                                            · exact Or.inl (fast9 654820000545 0 1 2 3 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                            · rcases e43 G with r5_7|b5_7
                                              · rcases e59 G with r9_11|b9_11
                                                · exact Or.inl (fast9 141387727306785 0 1 4 5 6 7 8 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                                · exact Or.inr (fast10 74013712344865 0 1 10 11 9 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 185818948256545 0 1 2 3 7 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 3712876106785 0 1 10 2 3 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 179222698358305 0 1 10 5 4 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 179222133363745 0 1 10 2 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 74218478213665 0 1 10 11 7 6 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 179809963505185 0 1 10 7 6 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 74248794184225 0 1 10 11 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 74355917166625 0 1 10 11 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 179728359131425 0 1 10 7 6 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 179221560723745 0 1 10 7 6 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_0 G b0_11))
  · rcases e59 G with r9_11|b9_11
    · rcases e52 G with r7_8|b7_8
      · rcases e49 G with r6_9|b6_9
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 88414170120225 0 1 5 4 11 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
          · rcases e38 G with r4_8|b4_8
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 151141311578145 0 1 5 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e48 G with r6_8|b6_8
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 111551443894305 0 1 5 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 111570503073825 0 1 5 4 10 11 9 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) r6_8 (r8_0 G r0_8))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 132393779331105 0 1 5 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 130330785764385 0 1 5 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                            · rcases e32 G with r3_8|b3_8
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 94871535781665 0 1 5 9 11 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_0 G r0_8))
                                · exact Or.inr (fast10 186231191468065 0 1 4 6 7 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186326418936865 0 1 4 2 3 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186300653331745 0 1 4 5 2 3 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 151078159209505 0 1 4 2 3 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                · exact Or.inr (fast10 11440048264225 0 1 4 2 3 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 186116083167745 0 2 3 9 8 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186232047096865 0 1 4 2 3 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186261994427425 0 1 4 2 3 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 130293537413665 0 1 4 6 7 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))

theorem b910_707 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (b3_9 : G.blue 3 9) (b7_11 : G.blue 7 11) (b0_11 : G.blue 0 11) (r5_8 : G.red 5 8) (b2_4 : G.blue 2 4) (_r1_8 : G.red 1 8) (b7_10 : G.blue 7 10) (_r1_9 : G.red 1 9) (r5_9 : G.red 5 9) (r0_8 : G.red 0 8) (b5_6 : G.blue 5 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e11 G with r1_3|b1_3
    · rcases e7 G with r0_9|b0_9
      · rcases e27 G with r2_11|b2_11
        · exact Or.inl (fast9 95206548452385 0 1 3 2 11 10 8 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) r5_9 (r9_0 G r0_9))
        · rcases e52 G with r7_8|b7_8
          · rcases e39 G with r4_9|b4_9
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 650235098145 0 1 3 2 6 7 8 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_4 G r4_8) r4_9 (r9_0 G r0_9))
              · rcases e51 G with r6_11|b6_11
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 111091597443105 0 1 5 4 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_0 G r0_8))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 111688597635105 0 1 5 8 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 186093793718785 0 2 3 9 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e57 G with r8_11|b8_11
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 6141812093985 0 1 3 2 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 8350859277345 0 1 3 2 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 8350862671905 0 1 5 4 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 6142684495905 0 1 7 6 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 93003230687265 0 1 3 10 11 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 185818376603425 0 1 7 4 5 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 649983439905 0 1 3 2 7 6 8 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_4 G r4_8) r4_9 (r9_0 G r0_9))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 93003230687265 0 1 3 10 11 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                            · rcases e15 G with r1_7|b1_7
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 444936299280 1 3 2 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 645663240225 0 1 3 6 7 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e35 G with r3_11|b3_11
                                        · exact Or.inl (fast9 76510556270625 0 1 3 11 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                                        · rcases e12 G with r1_4|b1_4
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 500772971280 1 3 2 8 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                                            · rcases e41 G with r4_11|b4_11
                                              · exact Or.inl (fast9 130382322742305 0 1 3 2 8 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_0 G r0_9))
                                              · rcases e14 G with r1_6|b1_6
                                                · rcases e47 G with r5_11|b5_11
                                                  · exact Or.inl (fast9 130382330606625 0 1 3 2 8 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                                                  · rcases e53 G with r7_9|b7_9
                                                    · exact Or.inl (fast9 500521313040 1 3 2 8 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                                                    · rcases e32 G with r3_8|b3_8
                                                      · rcases e2 G with r0_4|b0_4
                                                        · rcases e25 G with r2_9|b2_9
                                                          · exact Or.inl (fast9 503644227105 0 1 6 7 8 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                                          · rcases e10 G with r1_2|b1_2
                                                            · rcases e31 G with r3_7|b3_7
                                                              · exact Or.inl (fast9 649983443745 0 1 2 3 7 6 8 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) r4_9 (r9_0 G r0_9))
                                                              · rcases e19 G with r1_11|b1_11
                                                                · rcases e46 G with r5_10|b5_10
                                                                  · exact Or.inl (fast9 7237027775265 0 1 2 3 8 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                                                                  · exact Or.inr (fast10 186093794701825 0 2 3 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                                                · exact Or.inr (fast10 53328299203105 0 1 11 4 5 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                                            · exact Or.inr (fast10 176267195859745 0 1 2 3 9 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                                                        · exact Or.inr (fast10 148710652260865 0 2 3 9 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                      · exact Or.inr (fast10 176284375724545 0 2 3 8 9 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                                                · exact Or.inr (fast10 181420551661345 0 1 6 7 10 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                                          · exact Or.inr (fast10 185819734435105 0 1 4 5 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 179222953215265 0 1 10 3 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 113912535220480 2 4 5 6 7 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_2 G b2_8))
                              · exact Or.inr (fast10 185818343180065 0 1 7 6 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e43 G with r5_7|b5_7
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 74308847665185 0 1 10 11 8 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 179665327117345 0 1 10 2 3 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 186043042504960 2 3 9 8 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_2 G b2_11))
                  · exact Or.inr (fast10 94783361655040 2 3 9 8 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
            · exact Or.inr (fast10 186094614557185 0 2 3 9 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e40 G with r4_10|b4_10
            · rcases e51 G with r6_11|b6_11
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 129766400458785 0 1 5 4 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                · rcases e58 G with r9_10|b9_10
                  · rcases e12 G with r1_4|b1_4
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 131981497270305 0 1 4 5 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 113903690514465 0 1 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 76519195410465 0 1 6 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 581487073825 0 1 6 4 5 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 186261994427425 0 1 4 2 3 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186398984569345 0 2 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 129967196872960 2 3 9 8 7 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
            · exact Or.inr (fast10 186115546427905 0 2 3 9 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 185957175604225 0 9 3 2 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 185819736650785 0 1 3 2 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 176220771070465 0 2 3 9 8 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))

theorem b910_708 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (r5_6 : G.red 5 6) (b4_9 : G.blue 4 9) (b4_10 : G.blue 4 10) (r3_8 : G.red 3 8) (b2_4 : G.blue 2 4) (r0_4 : G.red 0 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · exact Or.inl (fast9 87975552172065 0 1 8 3 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
  · rcases e17 G with r1_9|b1_9
    · exact Or.inl (fast9 88168825700385 0 1 9 3 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
    · rcases e30 G with r3_6|b3_6
      · rcases e18 G with r1_10|b1_10
        · exact Or.inl (fast9 3317451804705 0 1 10 8 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 113902603096065 0 4 5 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e23 G with r2_7|b2_7
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 52778295182625 0 1 11 3 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150635042461185 0 4 5 6 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 111276570190080 2 3 9 8 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_2 G r2_7))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 298089787425 0 1 3 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                      · exact Or.inr (fast10 76594420252705 0 1 5 11 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 169758591234625 0 2 3 1 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 92373598674945 0 3 8 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 727014843265 0 3 2 7 6 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e9 G with r0_11|b0_11
        · exact Or.inl (fast9 167157244780545 0 4 5 6 7 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e54 G with r7_10|b7_10
          · rcases e26 G with r2_10|b2_10
            · rcases e43 G with r5_7|b5_7
              · rcases e53 G with r7_9|b7_9
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 435679740705 0 1 2 3 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 8836160317185 0 4 5 6 7 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 150922321731840 2 3 8 9 7 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) r5_6 r6_11 (r11_10 G) (r10_2 G r2_10))
                      · exact Or.inr (fast10 113911207052065 0 1 2 3 6 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 186024781702945 0 1 9 7 6 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 185818626418465 0 1 5 7 6 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186105328924705 0 1 8 9 4 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 185819733452065 0 1 5 4 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_709 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (r5_6 : G.red 5 6) (b4_9 : G.blue 4 9) (b4_10 : G.blue 4 10) (r3_8 : G.red 3 8) (b2_4 : G.blue 2 4) (_b0_4 : G.blue 0 4) (r1_4 : G.red 1 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · exact Or.inl (fast9 590109437985 0 1 4 5 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
  · rcases e59 G with r9_11|b9_11
    · rcases e18 G with r1_10|b1_10
      · exact Or.inl (fast9 10412413313040 1 4 5 6 7 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10))
      · rcases e53 G with r7_9|b7_9
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 9931663306785 0 1 4 5 6 7 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_8 r8_10 (r10_0 G r0_10))
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 362514297360 1 2 3 8 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_1 G r1_4))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 517095002145 0 1 4 5 6 7 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
              · rcases e47 G with r5_11|b5_11
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 111276570190080 2 3 9 8 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_2 G r2_7))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 158910907572240 1 4 5 6 7 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) r9_11 (r11_1 G r1_11))
                    · exact Or.inr (fast10 169325956047745 0 3 2 7 6 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 111712107242305 0 3 2 1 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e47 G with r5_11|b5_11
          · rcases e30 G with r3_6|b3_6
            · rcases e34 G with r3_10|b3_10
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 8349504725025 0 1 4 5 6 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150635060355105 0 1 4 5 6 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 113902603096080 1 4 5 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 123733783238160 1 4 5 6 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 123147001239585 0 1 4 5 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 111276570190080 2 3 9 8 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_2 G r2_7))
                            · exact Or.inr (fast10 727014843265 0 3 2 7 6 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 74330969343265 0 1 10 11 2 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 3962225181985 0 1 10 3 2 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 663693321505 0 1 5 4 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 76529995743265 0 1 5 11 10 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e11 G with r1_3|b1_3
      · exact Or.inl (fast9 92373598674960 1 3 8 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_1 G r1_4))
      · exact Or.inr (fast10 149095500362305 0 2 3 1 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))

theorem b910_710 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (r5_6 : G.red 5 6) (b4_9 : G.blue 4 9) (b4_10 : G.blue 4 10) (r3_8 : G.red 3 8) (_b2_4 : G.blue 2 4) (b0_4 : G.blue 0 4) (b1_4 : G.blue 1 4) (r9_11 : G.red 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · exact Or.inl (fast9 149078906572800 3 7 6 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9))
  · rcases e53 G with r7_9|b7_9
    · rcases e28 G with r3_4|b3_4
      · exact Or.inl (fast9 167569561620480 3 4 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 92786201207040 2 3 8 10 11 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5))
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 113903124418560 3 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
          · rcases e5 G with r0_7|b0_7
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 130316018664225 0 1 2 3 8 10 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_0 G r0_7))
              · rcases e30 G with r3_6|b3_6
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 109214978568225 0 1 10 8 9 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 113903925215265 0 1 6 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 92992601874465 0 1 8 10 11 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 95140291027200 2 3 6 5 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 113903125151745 0 7 6 3 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) r3_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 113903410356480 2 3 7 6 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 150784867057665 0 9 8 3 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 169326522418465 0 1 5 3 2 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 151075478455585 0 1 5 3 2 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 150634824877345 0 1 5 3 2 7 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 149078902068225 0 7 6 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e52 G with r7_8|b7_8
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 149079187279905 0 1 7 6 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 149078902064385 0 7 6 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 169759178425360 1 7 6 2 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                                · exact Or.inr (fast10 74111959501345 0 1 10 11 4 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                              · exact Or.inr (fast10 75868034209825 0 1 5 11 10 7 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_0 G b0_4))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 130039689519360 2 3 7 9 8 10 11 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_2 G r2_6))
                        · exact Or.inr (fast10 74393134331425 0 1 10 11 5 2 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e54 G with r7_10|b7_10
                          · rcases e47 G with r5_11|b5_11
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 95140291027200 2 3 6 5 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 132377670070305 0 1 3 6 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e17 G with r1_9|b1_9
                                      · exact Or.inl (fast9 94796773343265 0 1 9 3 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e51 G with r6_11|b6_11
                                        · rcases e50 G with r6_10|b6_10
                                          · rcases e37 G with r4_7|b4_7
                                            · exact Or.inl (fast9 167569528197120 3 6 5 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                                            · rcases e14 G with r1_6|b1_6
                                              · exact Or.inl (fast9 132377653297185 0 1 6 3 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                              · rcases e27 G with r2_11|b2_11
                                                · exact Or.inl (fast9 164052307288320 2 3 9 8 10 7 6 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_11 (r11_2 G r2_11))
                                                · exact Or.inr (fast10 113976671733025 0 1 6 7 2 11 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 130469379703585 0 1 2 7 6 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 113976705286945 0 1 2 7 6 11 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 149161077244705 0 1 2 7 6 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 727866168865 0 1 5 4 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 74393134331425 0 1 10 11 5 2 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 130469631361825 0 1 2 6 7 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 728117957665 0 1 5 2 3 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e17 G with r1_9|b1_9
                  · rcases e9 G with r0_11|b0_11
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 167350833795105 0 1 9 8 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 158894294844705 0 1 8 3 2 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 158619173670945 0 1 8 9 3 7 6 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_0 G r0_11))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 167415409301025 0 1 8 9 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 75868285868065 0 1 5 11 10 6 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_0 G b0_4))
                              · exact Or.inr (fast10 148435774358305 0 1 2 3 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 113537595054625 0 1 8 9 4 11 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 113475586117665 0 1 9 8 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 148668413920545 0 1 9 3 2 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                          · exact Or.inr (fast10 186113952282145 0 1 4 9 8 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 185845248508705 0 1 2 3 4 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e54 G with r7_10|b7_10
                      · rcases e8 G with r0_10|b0_10
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 151141023240225 0 1 6 7 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 151067476127745 0 7 6 5 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 80634303248385 0 7 6 11 9 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 129965844961825 0 1 9 8 4 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 111776566293520 1 6 3 2 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 167363154551040 2 3 9 7 6 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11))
                            · exact Or.inr (fast10 169548134774305 0 1 9 8 5 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169548229998625 0 1 9 8 4 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 167127750956065 0 1 5 2 3 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                    · exact Or.inr (fast10 654818563105 0 1 5 2 3 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
            · rcases e26 G with r2_10|b2_10
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 115964994658560 2 3 7 6 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10))
                · rcases e18 G with r1_10|b1_10
                  · rcases e48 G with r6_8|b6_8
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 3815692588065 0 1 10 2 3 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 3712874468385 0 1 10 2 3 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 127033858348065 0 1 10 2 3 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 115810085402640 1 7 6 8 9 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_1 G r1_10))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 74248542523425 0 1 10 11 7 6 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                · exact Or.inr (fast10 129743253252385 0 1 7 6 4 10 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 129745211118625 0 1 5 2 3 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 518234985505 0 1 5 2 3 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 73670120207905 0 1 10 11 5 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e51 G with r6_11|b6_11
                · rcases e11 G with r1_3|b1_3
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 113903690330145 0 1 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 167569558348560 1 3 2 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 113538962039040 2 3 8 9 7 11 10 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_2 G r2_6))
                          · exact Or.inr (fast10 57177445791265 0 1 11 10 5 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e18 G with r1_10|b1_10
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 151140776812560 1 3 7 6 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_1 G r1_10))
                            · exact Or.inr (fast10 363616172065 0 1 5 8 9 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e47 G with r5_11|b5_11
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 132187372396800 2 3 9 7 6 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                · exact Or.inr (fast10 74112496371745 0 1 10 11 4 9 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 75869141366305 0 1 5 11 10 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 76594416911905 0 1 4 11 10 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 113548885952545 0 1 4 9 8 11 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e48 G with r6_8|b6_8
                      · rcases e7 G with r0_9|b0_9
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 106207410930465 0 1 2 3 7 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 74321842163745 0 1 10 11 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 130039689519360 2 3 7 9 8 10 11 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_2 G r2_6))
                                · exact Or.inr (fast10 113252538790945 0 1 3 2 5 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 92992350216225 0 1 8 10 11 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 113540296149025 0 1 8 9 4 11 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e9 G with r0_11|b0_11
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 158910937842465 0 1 2 3 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 158894294844705 0 1 8 3 2 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 726442210945 0 7 6 4 5 2 3 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_1 G b1_3) b1_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 726444561505 0 7 6 2 3 1 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 185818057832545 0 7 6 4 5 1 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 149159924872225 0 1 3 2 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 518237074465 0 1 3 2 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 582661583905 0 1 3 2 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 148436908659745 0 1 5 2 3 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
    · rcases e50 G with r6_10|b6_10
      · rcases e27 G with r2_11|b2_11
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 165506653036800 2 3 4 5 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11))
          · rcases e44 G with r5_8|b5_8
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 167140384907520 2 3 8 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11))
              · rcases e19 G with r1_11|b1_11
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 158910658916880 1 2 3 7 6 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) r9_11 (r11_1 G r1_11))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 53219099169825 0 1 11 2 3 9 8 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_6 (r6_0 G r0_6))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 53357542674465 0 1 11 7 6 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                      · exact Or.inr (fast10 582409921345 0 3 2 1 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 151140776812800 2 3 7 6 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 123435363620385 0 1 8 9 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · exact Or.inr (fast10 186033371510800 1 8 9 7 6 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 57726944634145 0 1 11 10 2 3 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 b4_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 362509015585 0 1 5 8 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · rcases e16 G with r1_8|b1_8
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 132230919770145 0 1 8 9 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 94848027758625 0 1 8 9 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
              · exact Or.inr (fast10 76448706994945 0 3 2 11 10 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 167414973532705 0 1 8 9 7 6 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
      · rcases e27 G with r2_11|b2_11
        · rcases e24 G with r2_8|b2_8
          · rcases e34 G with r3_10|b3_10
            · rcases e9 G with r0_11|b0_11
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 158910619080225 0 1 6 7 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                · rcases e29 G with r3_5|b3_5
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 115965529432320 2 3 5 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10))
                    · exact Or.inr (fast10 10331413023265 0 1 5 4 8 9 7 6 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_2 G b2_10) (b2_0 G b0_2))
                  · exact Or.inr (fast10 370500147745 0 1 6 7 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 186253273464865 0 1 5 4 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 9158598564385 0 1 4 8 9 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 6087951780385 0 1 5 4 10 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
        · exact Or.inr (fast10 167488272927265 0 1 4 8 9 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))

theorem b910_711 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (r5_6 : G.red 5 6) (b4_9 : G.blue 4 9) (b4_10 : G.blue 4 10) (r3_8 : G.red 3 8) (b2_4 : G.blue 2 4) (b0_4 : G.blue 0 4) (b1_4 : G.blue 1 4) (b9_11 : G.blue 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e23 G with r2_7|b2_7
  · rcases e48 G with r6_8|b6_8
    · rcases e41 G with r4_11|b4_11
      · exact Or.inl (fast9 92374419513600 2 3 8 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7))
      · rcases e6 G with r0_8|b0_8
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 73707947054625 0 1 10 11 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_0 G r0_8))
          · rcases e53 G with r7_9|b7_9
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 132325258052385 0 1 2 3 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 148462343758080 2 3 4 5 6 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 r6_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 131981174138145 0 1 6 7 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e44 G with r5_8|b5_8
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 148659929882880 2 3 9 8 5 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 57198637359360 2 3 11 10 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7))
                          · exact Or.inr (fast10 92801409260065 0 1 6 10 11 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 113610478623265 0 1 5 8 9 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 123580218645025 0 1 6 7 8 9 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · rcases e30 G with r3_6|b3_6
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 131981711000865 0 1 6 3 2 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 148462343758080 2 3 4 5 6 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 r6_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                  · exact Or.inr (fast10 113594419681825 0 1 6 7 9 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 92773307095585 0 1 4 10 11 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · rcases e11 G with r1_3|b1_3
          · rcases e50 G with r6_10|b6_10
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 8350859277345 0 1 3 2 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e43 G with r5_7|b5_7
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 113251183506465 0 1 3 2 7 11 10 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_0 G r0_5))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 148449476747520 2 3 8 4 5 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 148462343758080 2 3 4 5 6 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 r6_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 150858400538880 2 3 9 8 6 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                          · exact Or.inr (fast10 149095498143265 0 1 5 4 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 150858400538880 2 3 9 8 6 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                        · exact Or.inr (fast10 151115827251745 0 1 5 4 6 7 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (fast10 149096655880225 0 1 5 7 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
            · rcases e15 G with r1_7|b1_7
              · rcases e22 G with r2_6|b2_6
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 111276051144960 2 3 9 8 10 11 7 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) r5_6 (r6_2 G r2_6))
                  · exact Or.inr (fast10 149096941944865 0 1 4 5 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 149095598785825 0 1 5 4 2 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 149096940830785 0 4 5 1 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 149095500362305 0 2 3 1 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
    · rcases e26 G with r2_10|b2_10
      · rcases e5 G with r0_7|b0_7
        · rcases e30 G with r3_6|b3_6
          · rcases e17 G with r1_9|b1_9
            · exact Or.inl (fast9 148659823990305 0 1 9 8 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 148462310334720 2 3 6 5 4 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
              · rcases e15 G with r1_7|b1_7
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 113903338017825 0 1 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 111276051144960 2 3 9 8 10 11 7 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) r5_6 (r6_2 G r2_6))
                      · exact Or.inr (fast10 151141060575265 0 1 5 7 6 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                    · exact Or.inr (fast10 111566224886305 0 1 5 4 10 11 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_0 G b0_2))
                · exact Or.inr (fast10 132376060037665 0 1 7 6 8 9 11 10 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_0 G b0_2))
          · exact Or.inr (fast10 92801492818465 0 1 4 10 11 9 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 111568909238305 0 1 5 4 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 151139986442785 0 1 5 4 6 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
  · rcases e16 G with r1_8|b1_8
    · rcases e49 G with r6_9|b6_9
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 92923345539105 0 1 8 10 11 7 6 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_0 G r0_3))
        · rcases e18 G with r1_10|b1_10
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 74257417654305 0 1 10 11 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
            · exact Or.inr (fast10 149096652743425 0 3 2 7 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 74013141805345 0 1 10 11 9 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 111534264289825 0 1 5 4 10 11 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
    · exact Or.inr (fast10 94848313395745 0 1 8 9 11 10 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))

theorem b910_712 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (r5_6 : G.red 5 6) (b4_9 : G.blue 4 9) (b4_10 : G.blue 4 10) (b3_8 : G.blue 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · rcases e47 G with r5_11|b5_11
    · rcases e20 G with r2_4|b2_4
      · exact Or.inl (fast9 130039539114240 2 3 7 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
      · rcases e5 G with r0_7|b0_7
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 95140240883745 0 1 4 5 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 148805852873505 0 1 2 3 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
            · rcases e9 G with r0_11|b0_11
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 158837072297985 0 7 6 5 4 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 167569561616385 0 4 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 167569561620480 3 4 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 148804318798080 2 3 7 6 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 95140291018785 0 1 6 5 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 111276570190080 2 3 9 8 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_2 G r2_7))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 161990966280225 0 1 10 8 9 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_0 G r0_11))
                              · rcases e59 G with r9_11|b9_11
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 113903124418560 3 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                                    · exact Or.inr (fast10 169832436225040 1 6 7 2 3 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_1 G b1_10))
                                  · exact Or.inr (fast10 150664282531105 0 1 6 7 2 3 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                · exact Or.inr (fast10 151139902968865 0 1 5 2 3 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 111276570190080 2 3 9 8 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_2 G r2_7))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 161990722977825 0 1 10 8 9 7 6 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) r5_11 (r11_0 G r0_11))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 111276570189825 0 3 9 8 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 590142022945 0 1 5 4 2 7 6 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                          · exact Or.inr (fast10 151067002815265 0 1 2 3 8 9 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
              · rcases e50 G with r6_10|b6_10
                · rcases e45 G with r5_9|b5_9
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 146460373950720 2 3 9 8 10 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_2 G r2_5))
                    · exact Or.inr (fast10 186324274926625 0 1 5 2 3 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186251264672545 0 1 2 3 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186251391484705 0 1 2 3 8 9 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 130039689519360 2 3 7 9 8 10 11 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_2 G r2_6))
          · exact Or.inr (fast10 372205975585 0 1 5 4 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 76381701970465 0 1 5 11 10 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_713 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (b5_6 : G.blue 5 6) (r7_9 : G.red 7 9) (r1_2 : G.red 1 2) (b0_6 : G.blue 0 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e14 G with r1_6|b1_6
  · exact Or.inl (fast9 130041023312400 1 2 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
  · rcases e6 G with r0_8|b0_8
    · exact Or.inl (fast9 132325258052385 0 1 2 3 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 98373541577505 0 1 2 3 11 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
      · rcases e39 G with r4_9|b4_9
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 88443587150625 0 1 2 3 11 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 95137821180705 0 1 2 3 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
            · rcases e23 G with r2_7|b2_7
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 76373923733760 2 3 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167569491247905 0 1 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 113903874884385 0 1 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 76375524913680 1 2 3 11 10 8 9 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_7 (r7_1 G r1_7))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e24 G with r2_8|b2_8
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 131981180739840 2 3 6 7 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 9179476926720 2 3 6 7 9 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_2 G r2_8))
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 113903941988880 1 2 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                  · exact Or.inr (fast10 186033665146945 0 8 9 1 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 148805856272640 2 3 5 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                              · exact Or.inr (fast10 726728538145 0 1 7 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 148668419416320 2 3 9 4 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 111276436496640 2 3 9 8 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_2 G r2_7))
                              · rcases e58 G with r9_10|b9_10
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 95138894918160 1 2 3 7 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_1 G r1_4))
                                  · exact Or.inr (fast10 727267619425 0 2 3 6 7 1 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 186397342319905 0 1 6 3 2 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 148805856272640 2 3 5 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 167432152953360 1 2 3 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                          · exact Or.inr (fast10 169326523265665 0 2 3 5 4 7 6 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_1 G b1_6) b1_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e59 G with r9_11|b9_11
                          · rcases e58 G with r9_10|b9_10
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 113903874884385 0 1 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e34 G with r3_10|b3_10
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 115965274632720 1 2 3 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_1 G r1_10))
                                    · exact Or.inr (fast10 185819197682305 0 2 3 5 4 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e26 G with r2_10|b2_10
                                      · rcases e32 G with r3_8|b3_8
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 148870277382945 0 1 2 3 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                          · rcases e24 G with r2_8|b2_8
                                            · rcases e43 G with r5_7|b5_7
                                              · exact Or.inl (fast9 132393176736000 2 3 7 5 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                              · rcases e1 G with r0_3|b0_3
                                                · exact Or.inl (fast9 148804510716705 0 1 2 7 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                                · rcases e46 G with r5_10|b5_10
                                                  · exact Or.inl (fast9 76455524901120 2 3 7 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8))
                                                  · rcases e12 G with r1_4|b1_4
                                                    · exact Or.inl (fast9 95138894918160 1 2 3 7 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_1 G r1_4))
                                                    · exact Or.inr (fast10 113250863917345 0 1 4 7 6 11 10 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 726980196385 0 1 6 7 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 726980200225 0 1 6 7 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 129744926033185 0 1 5 3 2 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 444935587105 0 1 5 3 2 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                · exact Or.inr (fast10 185818595821345 0 1 6 7 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186398731927585 0 1 5 4 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 169906057510945 0 1 5 4 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e47 G with r5_11|b5_11
                · rcases e32 G with r3_8|b3_8
                  · rcases e34 G with r3_10|b3_10
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 141083509408545 0 1 2 3 9 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 123435370225920 2 3 8 9 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 106172941615905 0 1 2 3 7 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 80780555854080 2 3 7 11 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e57 G with r8_11|b8_11
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 163161521467920 1 2 3 10 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_1 G r1_11))
                                  · rcases e44 G with r5_8|b5_8
                                    · rcases e28 G with r3_4|b3_4
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 167488276008960 3 4 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11))
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 111551192371200 3 4 5 8 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6))
                                          · exact Or.inr (fast10 94560838649665 0 4 5 1 11 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 57177448867105 0 1 11 10 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 57900563629345 0 1 11 10 2 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 149160006518305 0 1 5 4 6 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 149095582008865 0 1 5 4 6 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 158743342301985 0 1 2 3 7 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 185819163035425 0 1 5 4 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 106172941615905 0 1 2 3 7 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 727547414305 0 1 5 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e34 G with r3_10|b3_10
                  · rcases e32 G with r3_8|b3_8
                    · rcases e29 G with r3_5|b3_5
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 132325261451520 2 3 5 4 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e59 G with r9_11|b9_11
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 113903874884385 0 1 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 169476566221825 0 9 8 2 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169906023695905 0 1 5 6 7 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 11649649215265 0 1 5 4 6 7 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e41 G with r4_11|b4_11
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 148804511281680 1 2 3 7 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_1 G r1_4))
                            · exact Or.inr (fast10 169326208579105 0 1 4 6 7 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169326522418465 0 1 5 3 2 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169540956747265 0 8 9 6 7 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169334832313345 0 8 3 2 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 75868604622625 0 1 5 11 10 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
        · rcases e43 G with r5_7|b5_7
          · rcases e27 G with r2_11|b2_11
            · rcases e57 G with r8_11|b8_11
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 70804423901985 0 1 2 11 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 123516826436385 0 1 2 3 9 8 11 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_0 G r0_5))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 105851357049360 1 2 3 9 8 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_1 G r1_4))
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 148805852873505 0 1 2 3 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 111275900739840 2 3 9 8 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 164052726063360 2 3 9 8 10 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_7 r7_11 (r11_2 G r2_11))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 163163525886480 1 2 3 10 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_1 G r1_11))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 161991006101760 2 3 10 8 9 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) r6_11 (r11_2 G r2_11))
                                  · exact Or.inr (fast10 95220021002305 0 7 6 1 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167569491247905 0 1 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 185818057967425 0 7 6 1 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 149095498147105 0 1 5 4 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 167569495630080 2 3 4 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e15 G with r1_7|b1_7
                              · rcases e18 G with r1_10|b1_10
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 150664237167120 1 2 3 7 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_1 G r1_10))
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 113903874884385 0 1 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 151076598731280 1 2 6 7 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_1 G r1_10))
                                      · rcases e45 G with r5_9|b5_9
                                        · exact Or.inl (fast9 151076553634320 1 2 3 7 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_1 G r1_10))
                                        · exact Or.inr (fast10 299191662625 0 1 5 9 8 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 148436910617185 0 2 3 4 5 1 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 169326809461345 0 2 3 4 5 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) (b5_1 G b1_5) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 148436908529185 0 1 5 4 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 148805852873505 0 1 2 3 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · exact Or.inr (fast10 169840779591745 0 7 6 1 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e32 G with r3_8|b3_8
              · rcases e28 G with r3_4|b3_4
                · rcases e24 G with r2_8|b2_8
                  · rcases e54 G with r7_10|b7_10
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 129766003852065 0 1 2 3 8 10 11 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_0 G r0_5))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 435679740705 0 1 2 3 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167127653106465 0 1 2 3 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 113839454757120 2 3 4 5 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 148804510716705 0 1 2 7 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 148846441507105 0 1 6 5 4 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 130088556562465 0 1 5 4 9 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 169539645241345 0 8 9 4 5 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 57837480313345 0 2 11 10 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 169767227164705 0 1 6 5 4 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) b2_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e54 G with r7_10|b7_10
                  · rcases e58 G with r9_10|b9_10
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 148870277382945 0 1 2 3 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · exact Or.inr (fast10 169325383546945 0 7 6 1 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 132602823726625 0 1 5 4 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 131943982454305 0 1 5 4 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 169694161303585 0 1 5 4 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e41 G with r4_11|b4_11
            · rcases e51 G with r6_11|b6_11
              · rcases e32 G with r3_8|b3_8
                · rcases e11 G with r1_3|b1_3
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 123146755130145 0 1 2 3 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 141173159707425 0 1 2 3 8 9 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_4 G r4_11) (r4_0 G r0_4))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 113903874884385 0 1 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 129766397068065 0 1 2 3 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 132230601019920 1 2 8 9 7 6 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_1 G r1_3))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 148804561048080 1 2 6 7 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_1 G r1_3))
                                · exact Or.inr (fast10 11211598239745 0 8 9 4 5 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_0 G b0_10))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 74184369672720 1 2 10 11 6 7 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_1 G r1_3))
                            · exact Or.inr (fast10 11511642065185 0 1 6 7 5 4 9 8 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 663127339585 0 2 3 1 6 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 516557281825 0 1 5 7 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · rcases e32 G with r3_8|b3_8
                · rcases e15 G with r1_7|b1_7
                  · rcases e26 G with r2_10|b2_10
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 129763856892705 0 1 2 3 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 95140236767760 1 2 3 4 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_1 G r1_7))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 141036263780880 1 2 3 9 8 5 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_1 G r1_7))
                          · exact Or.inr (fast10 507936021025 0 1 6 7 5 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 74330406388225 0 2 10 11 6 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 169541557813345 0 8 9 4 5 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 516557281825 0 1 5 7 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e32 G with r3_8|b3_8
              · rcases e34 G with r3_10|b3_10
                · rcases e17 G with r1_9|b1_9
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 113903941988880 1 2 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e15 G with r1_7|b1_7
                        · rcases e24 G with r2_8|b2_8
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167569491247905 0 1 2 3 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 113903690330640 1 2 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 113251048833825 0 1 2 3 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 111703513854480 1 2 4 5 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_1 G r1_9))
                                    · exact Or.inr (fast10 662586287905 0 1 5 7 6 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 130404926881825 0 1 6 7 5 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 169831647692065 0 1 6 3 2 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 662842126945 0 2 3 6 7 1 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 130403847914785 0 1 6 3 2 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 169541241405505 0 8 9 1 6 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 131942556539425 0 1 5 7 6 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 516557281825 0 1 5 7 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_714 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (b5_6 : G.blue 5 6) (r7_9 : G.red 7 9) (b1_2 : G.blue 1 2) (r1_6 : G.red 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · exact Or.inl (fast9 132324771520545 0 1 6 7 9 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
  · rcases e8 G with r0_10|b0_10
    · exact Or.inl (fast9 98373055045665 0 1 6 7 11 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
    · rcases e28 G with r3_4|b3_4
      · rcases e3 G with r0_5|b0_5
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 105897847713825 0 1 6 7 9 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_11 (r11_3 G r3_11) r3_4 (r4_5 G) (r5_0 G r0_5))
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 434925760545 0 1 6 7 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
            · exact Or.inr (fast10 169906309169185 0 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e2 G with r0_4|b0_4
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 443514703905 0 1 6 7 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
            · rcases e59 G with r9_11|b9_11
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 113250830733345 0 1 6 7 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 88404436549665 0 1 6 7 11 9 8 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_4 (r4_0 G r0_4))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 6005488975905 0 1 6 7 10 8 9 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_4 (r4_0 G r0_4))
                    · exact Or.inr (fast10 11019148018465 0 1 2 3 8 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
              · rcases e23 G with r2_7|b2_7
                · rcases e30 G with r3_6|b3_6
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 6005488975905 0 1 6 7 10 8 9 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_4 (r4_0 G r0_4))
                    · exact Or.inr (fast10 149097192620065 0 1 5 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 169904701457185 0 1 2 3 6 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_5 G b5_6) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169905775182625 0 1 2 7 6 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 130041023442960 1 4 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
            · rcases e23 G with r2_7|b2_7
              · rcases e59 G with r9_11|b9_11
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 148804561047585 0 1 6 7 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 148805857255680 2 3 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 57610845845520 1 6 11 10 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_1 G r1_7))
                        · exact Or.inr (fast10 662876660545 0 3 2 1 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e24 G with r2_8|b2_8
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 132393713475840 2 3 4 5 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                            · exact Or.inr (fast10 169326810571585 0 3 2 1 4 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169685708899105 0 1 2 8 9 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 93020511208225 0 1 2 10 11 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e24 G with r2_8|b2_8
                  · rcases e26 G with r2_10|b2_10
                    · rcases e30 G with r3_6|b3_6
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 130363045201185 0 1 6 3 2 10 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_0 G r0_9))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158838678373665 0 1 6 3 2 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 148460963665185 0 1 6 7 2 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 151068768149760 2 3 4 5 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_2 G r2_10))
                              · exact Or.inr (fast10 169904617890625 0 3 2 1 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 151068768149760 2 3 4 5 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_2 G r2_10))
                        · exact Or.inr (fast10 169904701457185 0 1 2 3 6 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_5 G b5_6) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e22 G with r2_6|b2_6
                        · rcases e48 G with r6_8|b6_8
                          · rcases e54 G with r7_10|b7_10
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167157493158945 0 1 6 2 3 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 88478092304640 2 3 4 5 11 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 132325262434560 2 3 4 5 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 9240940925985 0 1 6 2 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 92774136808225 0 1 2 10 11 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 149097193603105 0 1 4 5 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 92801503658785 0 1 2 10 11 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 149095582991905 0 1 4 5 6 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 92803657499425 0 1 2 10 11 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e22 G with r2_6|b2_6
                      · rcases e50 G with r6_10|b6_10
                        · rcases e52 G with r7_8|b7_8
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 8351077389345 0 1 6 2 3 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 94590367637760 2 3 4 5 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 9240940925985 0 1 6 2 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                · exact Or.inr (fast10 105916736733985 0 1 2 8 9 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 169906310152225 0 1 4 5 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 113610620207905 0 1 2 8 9 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 169904699541025 0 1 4 5 6 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 113612774048545 0 1 2 8 9 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
              · rcases e45 G with r5_9|b5_9
                · rcases e41 G with r4_11|b4_11
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 141082216599585 0 1 6 7 9 5 4 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_0 G r0_3))
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 113903371894800 1 6 7 3 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                      · exact Or.inr (fast10 662590333825 0 3 2 7 6 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 167432156221440 3 4 5 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_3 G r3_11))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 130088272338960 1 3 4 5 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                        · exact Or.inr (fast10 169326241395745 0 1 3 2 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 132603978318625 0 1 2 7 6 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 148804561047585 0 1 6 7 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e47 G with r5_11|b5_11
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 123798982836240 1 6 7 3 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                        · exact Or.inr (fast10 662590333825 0 3 2 7 6 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e59 G with r9_11|b9_11
                          · rcases e16 G with r1_8|b1_8
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 148885880194320 1 6 7 3 2 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_1 G r1_8))
                              · exact Or.inr (fast10 169540990731265 0 8 9 2 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 290033412385 0 1 8 9 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 169875711853345 0 1 2 7 6 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 132603984216865 0 1 2 7 6 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 169841350673185 0 1 2 7 6 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e25 G with r2_9|b2_9
        · rcases e54 G with r7_10|b7_10
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167569273147425 0 1 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 113903656783905 0 1 6 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e48 G with r6_8|b6_8
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 167568987931920 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 141100731889185 0 1 6 8 9 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                    · exact Or.inr (fast10 169325382428545 0 7 6 5 4 3 2 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e47 G with r5_11|b5_11
                  · rcases e26 G with r2_10|b2_10
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 113903343509760 2 3 7 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 148778791245345 0 1 6 7 9 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                          · exact Or.inr (fast10 727868384065 0 3 2 1 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 176574819549985 0 1 2 3 4 5 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 185967861725185 0 9 8 6 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 132255766832400 1 6 7 9 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                    · exact Or.inr (fast10 169475123406145 0 9 8 1 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_1 G b1_8) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 167568987931920 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
            · exact Or.inr (fast10 57176055388705 0 1 11 10 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · rcases e47 G with r5_11|b5_11
          · rcases e50 G with r6_10|b6_10
            · rcases e52 G with r7_8|b7_8
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 129764979965985 0 1 6 7 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · rcases e15 G with r1_7|b1_7
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 141172413591585 0 1 6 7 8 9 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_5 G r5_11) (r5_0 G r0_5))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 70813427585040 1 4 5 11 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 74103520262160 1 6 10 11 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_1 G r1_7))
                          · exact Or.inr (fast10 169840190182945 0 1 5 4 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 148804561047585 0 1 6 7 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 74185124635920 1 6 10 11 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 74185130246160 1 6 10 11 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
                                · exact Or.inr (fast10 662837949985 0 1 5 6 7 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 169841596237345 0 1 4 6 7 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 662303045665 0 1 7 6 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e27 G with r2_11|b2_11
                · rcases e41 G with r4_11|b4_11
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 123146435384865 0 1 6 7 3 2 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 508219267105 0 1 5 6 7 8 9 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_0 G b0_4))
                  · exact Or.inr (fast10 169622871999265 0 1 2 9 8 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169833009252385 0 1 5 6 7 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167569273147425 0 1 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 186032355431425 0 8 9 2 3 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e52 G with r7_8|b7_8
            · rcases e18 G with r1_10|b1_10
              · rcases e23 G with r2_7|b2_7
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 150922768438800 1 6 8 9 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_1 G r1_10))
                  · exact Or.inr (fast10 169621252932385 0 1 2 9 8 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169540990731265 0 8 9 2 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 74328709691425 0 1 10 11 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 169622879863585 0 1 2 9 8 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_715 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (b5_6 : G.blue 5 6) (r7_9 : G.red 7 9) (b1_2 : G.blue 1 2) (b1_6 : G.blue 1 6) (r2_4 : G.red 2 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e44 G with r5_8|b5_8
  · exact Or.inl (fast9 94795305918720 2 3 9 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
  · rcases e46 G with r5_10|b5_10
    · exact Or.inl (fast9 60843589443840 2 3 11 7 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) r7_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4))
    · rcases e43 G with r5_7|b5_7
      · exact Or.inl (fast9 111275900739840 2 3 9 8 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4))
      · rcases e7 G with r0_9|b0_9
        · rcases e34 G with r3_10|b3_10
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 130362995069985 0 1 4 2 3 10 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_0 G r0_9))
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 130362997167105 0 5 4 2 3 10 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_0 G r0_9))
              · rcases e30 G with r3_6|b3_6
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 130039539114240 2 3 7 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 95138945245440 2 3 6 7 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e24 G with r2_8|b2_8
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 53430550816545 0 1 11 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 3936454993185 0 1 10 8 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 113903875015425 0 4 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                  · rcases e48 G with r6_8|b6_8
                                    · rcases e45 G with r5_9|b5_9
                                      · exact Or.inl (fast9 636251235585 0 7 6 8 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 130384469701665 0 1 3 2 8 10 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_0 G r0_9))
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 113903119913985 0 7 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 654537536545 0 1 3 2 6 7 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 74321848041505 0 1 10 11 5 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                · exact Or.inr (fast10 507936021025 0 1 6 7 5 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 57684251901985 0 1 11 10 5 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 61127132209185 0 1 11 7 6 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e51 G with r6_11|b6_11
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 113903941988385 0 1 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 436352791585 0 1 3 2 8 9 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                              · exact Or.inr (fast10 76454769920545 0 1 6 11 10 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                            · exact Or.inr (fast10 6087099484705 0 1 6 7 10 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                      · exact Or.inr (fast10 436352795425 0 1 2 3 8 9 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                · rcases e19 G with r1_11|b1_11
                  · rcases e39 G with r4_9|b4_9
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 57794422662945 0 1 11 10 7 3 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_4 r4_9 (r9_0 G r0_9))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 61125974844705 0 1 11 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 148435775341345 0 1 2 3 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 298372536865 0 1 4 9 8 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_5 G b5_8) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e37 G with r4_7|b4_7
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 57610661863680 2 3 11 10 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4))
                        · exact Or.inr (fast10 57681550285345 0 1 11 10 5 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 57176623585825 0 1 11 10 5 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57544113429025 0 1 11 10 9 8 5 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) b5_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
          · rcases e41 G with r4_11|b4_11
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 148804309950720 2 3 7 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 92990337353505 0 1 8 10 11 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 9083947489825 0 1 8 9 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 131942556539425 0 1 5 7 6 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · rcases e41 G with r4_11|b4_11
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 148804561608960 2 3 6 7 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
            · rcases e57 G with r8_11|b8_11
              · rcases e19 G with r1_11|b1_11
                · rcases e38 G with r4_8|b4_8
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 53220291919905 0 1 11 3 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 113491374055680 2 3 9 7 6 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_2 G r2_4))
                      · exact Or.inr (fast10 113975639425825 0 1 2 3 6 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 727551853345 0 1 2 3 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 148667156209920 2 3 9 7 6 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 146460365103360 2 3 9 8 10 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_2 G r2_4))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 130039540097280 2 3 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                        · exact Or.inr (fast10 57900593608225 0 1 11 10 5 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 57176624568865 0 1 11 10 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 149160009417505 0 1 2 3 6 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_5 G b5_6) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
          · rcases e34 G with r3_10|b3_10
            · rcases e38 G with r4_8|b4_8
              · rcases e30 G with r3_6|b3_6
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 150922835677440 2 4 8 9 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 113491625713920 2 3 9 6 7 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_2 G r2_4))
                    · exact Or.inr (fast10 93048477713185 0 1 2 10 11 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 57691695816960 2 3 11 10 6 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                  · exact Or.inr (fast10 111776599847425 0 2 3 6 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 130469351391265 0 1 6 7 5 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 111776532742945 0 1 2 3 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_716 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (b5_6 : G.blue 5 6) (r7_9 : G.red 7 9) (b1_2 : G.blue 1 2) (b1_6 : G.blue 1 6) (b2_4 : G.blue 2 4) (r0_9 : G.red 0 9) (r1_4 : G.red 1 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e21 G with r2_5|b2_5
  · exact Or.inl (fast9 123765929501985 0 1 4 5 2 3 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) r7_9 (r9_0 G r0_9))
  · rcases e46 G with r5_10|b5_10
    · exact Or.inl (fast9 111671301599265 0 1 4 5 10 11 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_7 r7_9 (r9_0 G r0_9))
    · rcases e32 G with r3_8|b3_8
      · rcases e47 G with r5_11|b5_11
        · exact Or.inl (fast9 88615380283425 0 1 4 5 11 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 106207297892385 0 1 4 5 7 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 113903875080225 0 1 4 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · rcases e8 G with r0_10|b0_10
              · rcases e48 G with r6_8|b6_8
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 654567493665 0 1 4 5 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 150656451305505 0 1 4 5 8 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 167363433480225 0 1 9 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 225072159265 0 1 9 8 5 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 185819453539105 0 1 2 3 4 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e19 G with r1_11|b1_11
                  · rcases e54 G with r7_10|b7_10
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 10412615749665 0 1 4 5 3 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 150931325018145 0 1 4 9 8 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_3 G r3_8) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 507967478305 0 1 5 7 6 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 75868034079265 0 1 5 11 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 57176338504225 0 1 11 10 5 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 169326779122465 0 1 2 3 4 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e59 G with r9_11|b9_11
        · rcases e5 G with r0_7|b0_7
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 141173700390945 0 1 4 5 8 9 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
            · rcases e51 G with r6_11|b6_11
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 141357696110625 0 1 4 5 3 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 88581389647905 0 1 4 5 11 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_0 G r0_9))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 10412347318305 0 1 4 5 7 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 150909699182625 0 1 4 9 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 516557281825 0 1 5 7 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 113903606648865 0 1 4 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 169325923497505 0 1 6 7 4 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e58 G with r9_10|b9_10
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 148805857247265 0 1 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · exact Or.inr (fast10 76381755054625 0 1 6 11 10 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 95073466358305 0 1 5 6 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · rcases e58 G with r9_10|b9_10
            · rcases e45 G with r5_9|b5_9
              · rcases e49 G with r6_9|b6_9
                · rcases e57 G with r8_11|b8_11
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 123491202588705 0 1 4 5 9 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 123799752364065 0 1 4 5 3 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 123799483932705 0 1 4 5 7 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 141083069878305 0 1 4 5 9 6 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 78718160819745 0 1 4 11 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 158675255918625 0 1 4 5 9 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_0 G r0_11))
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 71023307477025 0 1 4 11 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 185839049458465 0 1 2 3 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 129745213211425 0 1 2 3 5 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 57177445787425 0 1 11 10 5 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 113274016252705 0 1 2 3 8 11 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 582659368225 0 1 5 4 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 436634927905 0 1 2 3 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 8133216846625 0 1 2 3 8 9 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_5 G b5_10) b5_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 111566125046305 0 1 6 5 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_717 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (b5_6 : G.blue 5 6) (r7_9 : G.red 7 9) (b1_2 : G.blue 1 2) (_b1_6 : G.blue 1 6) (b2_4 : G.blue 2 4) (r0_9 : G.red 0 9) (_b1_4 : G.blue 1 4) (r2_8 : G.red 2 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · exact Or.inl (fast9 76511386306305 0 6 7 11 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
  · rcases e54 G with r7_10|b7_10
    · rcases e19 G with r1_11|b1_11
      · exact Or.inl (fast9 57828781877025 0 1 11 10 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e18 G with r1_10|b1_10
        · exact Or.inl (fast9 91913373902625 0 1 10 7 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 93012617094945 0 1 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e45 G with r5_9|b5_9
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 132255738896640 2 3 7 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
              · rcases e49 G with r6_9|b6_9
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 132256625598720 2 3 5 9 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                  · exact Or.inr (fast10 113252285887105 0 2 3 5 4 11 10 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10) b1_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e32 G with r3_8|b3_8
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 132325262434560 2 3 4 5 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e46 G with r5_10|b5_10
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 94803894739200 2 3 9 7 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_2 G r2_8))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 148817452212480 2 3 6 7 9 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8))
                            · exact Or.inr (fast10 74174219786785 0 1 10 11 4 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 129743250299425 0 1 7 6 5 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 123515542477345 0 1 7 6 9 8 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 74320282220065 0 1 10 11 4 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
            · rcases e32 G with r3_8|b3_8
              · rcases e48 G with r6_8|b6_8
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 130384469701665 0 1 3 2 8 10 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_0 G r0_9))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150793986520065 0 9 3 2 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 94598672359680 2 3 4 5 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_2 G r2_8))
                        · exact Or.inr (fast10 169326775906945 0 2 3 4 5 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169326242378305 0 2 3 1 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e34 G with r3_10|b3_10
                  · rcases e28 G with r3_4|b3_4
                    · rcases e27 G with r2_11|b2_11
                      · rcases e30 G with r3_6|b3_6
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 111704633517825 0 3 6 7 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 434672019745 0 1 7 6 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 164336190562560 2 3 4 5 10 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) r7_11 (r11_2 G r2_11))
                          · exact Or.inr (fast10 57617125775905 0 1 11 10 5 9 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 74255865087265 0 1 10 11 2 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                    · exact Or.inr (fast10 434672015905 0 1 7 6 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 3887120925985 0 1 10 3 2 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
              · exact Or.inr (fast10 516275149345 0 1 7 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · rcases e47 G with r5_11|b5_11
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 132255739879680 2 3 7 9 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
        · rcases e57 G with r8_11|b8_11
          · rcases e29 G with r3_5|b3_5
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 113903878160385 0 4 5 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57816702285345 0 1 11 10 8 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_7 r7_9 (r9_0 G r0_9))
                · rcases e30 G with r3_6|b3_6
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 76375410216960 3 4 5 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6))
                    · exact Or.inr (fast10 57176055388705 0 1 11 10 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 129743791469185 0 2 3 6 7 10 11 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11) b1_5 (b5_4 G) (b4_0 G b0_4))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57816702285345 0 1 11 10 8 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_7 r7_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 57176056371745 0 1 11 10 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 132313346474785 0 1 2 4 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 130384469701665 0 1 3 2 8 10 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_0 G r0_9))
        · exact Or.inr (fast10 131943985656865 0 1 3 2 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))

theorem b910_718 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (_b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (b5_6 : G.blue 5 6) (_r7_9 : G.red 7 9) (b1_2 : G.blue 1 2) (b1_6 : G.blue 1 6) (b2_4 : G.blue 2 4) (r0_9 : G.red 0 9) (_b1_4 : G.blue 1 4) (b2_8 : G.blue 2 8) (r6_10 : G.red 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · exact Or.inl (fast9 61127417413665 0 1 11 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
  · rcases e5 G with r0_7|b0_7
    · rcases e11 G with r1_3|b1_3
      · exact Or.inl (fast9 78719603453985 0 1 3 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
      · rcases e45 G with r5_9|b5_9
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 92978047641345 0 7 6 10 11 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_9 (r9_0 G r0_9))
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 92978048098305 0 7 6 10 11 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
            · rcases e9 G with r0_11|b0_11
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 167402376679425 0 4 5 9 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e54 G with r7_10|b7_10
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 167568736277505 0 7 6 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 167415258304545 0 1 8 9 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 167469908443905 0 7 2 3 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 163243710808065 0 7 6 10 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 167469908440065 0 7 3 2 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 53139358746145 0 1 11 8 9 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                          · rcases e59 G with r9_11|b9_11
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 163162099844865 0 7 6 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 162879739299585 0 9 8 10 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 186033664164880 1 8 9 2 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                                · exact Or.inr (fast10 371390559265 0 1 3 2 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 130330837453345 0 1 6 5 4 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                      · exact Or.inr (fast10 57544116143905 0 1 11 10 9 8 2 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) b2_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 57176055519265 0 1 11 10 7 6 5 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) b3_4 (b4_0 G b0_4))
              · rcases e54 G with r7_10|b7_10
                · rcases e58 G with r9_10|b9_10
                  · rcases e40 G with r4_10|b4_10
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 113540010627105 0 1 8 9 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 63107036094720 2 3 11 7 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_2 G r2_10))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 128196771079425 0 7 6 10 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 175962786710305 0 1 2 3 4 5 6 7 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 b8_11 (b11_0 G b0_11))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 167487138631680 3 7 6 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11))
                          · exact Or.inr (fast10 185830422771745 0 1 8 6 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 95211757781025 0 1 7 3 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 185839048471585 0 1 3 2 8 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 185818343306785 0 1 7 6 5 2 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186397291197985 0 1 3 4 5 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 185819736654625 0 1 2 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e54 G with r7_10|b7_10
          · rcases e40 G with r4_10|b4_10
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 8349958943745 0 7 3 2 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e51 G with r6_11|b6_11
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 76519681961985 0 7 3 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 5018218628865 0 5 4 10 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 113540010627105 0 1 8 9 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 113903338017825 0 1 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 113903690326785 0 3 2 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 516275153185 0 1 7 6 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 92361001087585 0 2 3 10 11 1 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e57 G with r8_11|b8_11
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 128197880643585 0 5 4 10 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 130395748511745 0 7 3 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 127098081533985 0 1 10 6 7 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 149066872799265 0 1 8 3 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 128196777672705 0 7 6 10 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 128196771079425 0 7 6 10 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 186034197694480 1 8 9 5 4 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_1 G b1_11))
                                  · exact Or.inr (fast10 74013433334305 0 1 10 11 9 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                            · exact Or.inr (fast10 363334154785 0 1 3 8 9 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                        · exact Or.inr (fast10 53139892275745 0 1 11 8 9 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                      · exact Or.inr (fast10 57520758917665 0 1 11 10 9 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                · rcases e18 G with r1_10|b1_10
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 109505895493665 0 1 10 6 7 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 53292027976225 0 1 11 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 74255781202465 0 1 10 11 6 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
            · rcases e52 G with r7_8|b7_8
              · rcases e9 G with r0_11|b0_11
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 162879739299585 0 9 8 10 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 186252103517200 1 6 7 2 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 186251264668705 0 1 3 2 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 57215530895905 0 1 11 10 4 5 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_0 G b0_2))
          · exact Or.inr (fast10 57764465347105 0 1 11 10 7 6 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
    · rcases e29 G with r3_5|b3_5
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 165225364131840 3 5 4 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_3 G r3_11))
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 78719603453985 0 1 3 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · exact Or.inr (fast10 436635907105 0 1 3 2 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e58 G with r9_10|b9_10
        · rcases e59 G with r9_11|b9_11
          · rcases e40 G with r4_10|b4_10
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 78435508035840 2 3 7 11 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
              · rcases e45 G with r5_9|b5_9
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 163243710812160 3 7 6 10 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_3 G r3_11))
                  · exact Or.inr (fast10 52796581242145 0 1 11 8 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 78719603453985 0 1 3 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 436634924065 0 1 3 2 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 57177448740385 0 1 11 10 4 2 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_5 b5_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 53075754645025 0 1 11 9 8 2 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 57546807707425 0 1 11 10 9 8 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_719 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (b5_6 : G.blue 5 6) (r7_9 : G.red 7 9) (b1_2 : G.blue 1 2) (b1_6 : G.blue 1 6) (b2_4 : G.blue 2 4) (r0_9 : G.red 0 9) (b1_4 : G.blue 1 4) (b2_8 : G.blue 2 8) (b6_10 : G.blue 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e59 G with r9_11|b9_11
  · rcases e41 G with r4_11|b4_11
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 130039540097280 2 3 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
      · rcases e45 G with r5_9|b5_9
        · rcases e52 G with r7_8|b7_8
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 111687177273345 0 6 7 8 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 53221243756800 2 3 11 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 111687143718945 0 1 7 8 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e1 G with r0_3|b0_3
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 53221092790305 0 1 11 4 5 9 8 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_0 G r0_3))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e49 G with r6_9|b6_9
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 148860429176865 0 1 8 7 6 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 76512562974720 3 5 4 11 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_3 G r3_9))
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 148667407306785 0 1 9 6 7 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                              · exact Or.inr (fast10 185967929938960 1 9 8 2 3 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_1 G b1_11))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 111705392881665 0 3 4 5 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 186324407764240 1 5 4 3 2 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_1 G b1_11))
                          · exact Or.inr (fast10 57827613083425 0 1 11 10 5 4 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                      · exact Or.inr (fast10 57544149567265 0 1 11 10 9 8 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) b2_4 (b4_5 G) b5_6 (b6_0 G b0_6))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e57 G with r8_11|b8_11
                      · rcases e27 G with r2_11|b2_11
                        · rcases e49 G with r6_9|b6_9
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 88607188595745 0 1 3 2 11 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 165271221838080 2 3 7 6 9 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 r9_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_2 G r2_11))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 158708510695680 2 3 7 6 9 5 4 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_11 (r11_2 G r2_11))
                                · exact Or.inr (fast10 5532797085985 0 1 7 6 10 5 4 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 167568959873280 2 3 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                            · exact Or.inr (fast10 516842367265 0 1 5 4 7 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                        · rcases e43 G with r5_7|b5_7
                          · rcases e40 G with r4_10|b4_10
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 116029351338240 2 3 7 5 4 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_2 G r2_10))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 8350495813665 0 1 3 7 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 149066509320225 0 1 8 7 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 130396016943360 2 3 7 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                                      · rcases e32 G with r3_8|b3_8
                                        · exact Or.inl (fast9 148748195205120 3 7 6 9 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8))
                                        · exact Or.inr (fast10 589289596705 0 1 7 6 4 5 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 61127053934625 0 1 11 7 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 113903609729025 0 4 5 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 57681555096865 0 1 11 10 2 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 148434947844385 0 1 7 6 5 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 148435517024545 0 1 4 5 7 6 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 129776820136225 0 1 4 5 6 10 11 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 7112554162465 0 1 4 5 6 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
          · rcases e1 G with r0_3|b0_3
            · rcases e19 G with r1_11|b1_11
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 62015038328865 0 1 11 4 5 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                · rcases e6 G with r0_8|b0_8
                  · rcases e17 G with r1_9|b1_9
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 53366948381985 0 1 11 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 105799947190305 0 1 9 5 4 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 150840600379425 0 1 9 3 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 132187651325985 0 1 9 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · exact Or.inr (fast10 131942842604065 0 1 4 5 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 11026879977505 0 1 4 5 6 7 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 7325187462160 1 4 5 2 3 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (fast10 7742085621025 0 1 4 5 2 3 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_0 G b0_8))
              · rcases e29 G with r3_5|b3_5
                · rcases e25 G with r2_9|b2_9
                  · rcases e9 G with r0_11|b0_11
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 123422484341505 0 3 2 9 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 158742804448545 0 1 7 3 2 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 158617445098785 0 1 8 9 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 161991134049825 0 1 10 8 9 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 165223104783105 0 3 2 9 8 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 57211553711905 0 1 11 10 5 4 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 57544149567265 0 1 11 10 9 8 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) b2_4 (b4_5 G) b5_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 185845252556065 0 1 4 5 2 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186188848825360 1 4 5 2 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 185845251458320 1 4 5 3 2 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
            · rcases e58 G with r9_10|b9_10
              · rcases e46 G with r5_10|b5_10
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 78718972535040 2 3 7 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                  · exact Or.inr (fast10 581519517985 0 1 4 5 6 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 5533902022945 0 1 4 5 10 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 7112554162465 0 1 4 5 6 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
        · rcases e19 G with r1_11|b1_11
          · rcases e5 G with r0_7|b0_7
            · rcases e34 G with r3_10|b3_10
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 57795344881185 0 1 11 10 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                · rcases e32 G with r3_8|b3_8
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 58783220908065 0 1 11 3 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 59955864425505 0 1 11 2 3 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                      · exact Or.inr (fast10 151002632357665 0 1 4 5 9 8 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 59955864425505 0 1 11 2 3 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                    · exact Or.inr (fast10 150929616824080 1 4 5 9 8 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_1 G b1_6))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 57816534515745 0 1 11 10 8 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 9165582080545 0 1 4 5 9 8 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · rcases e57 G with r8_11|b8_11
              · rcases e28 G with r3_4|b3_4
                · rcases e1 G with r0_3|b0_3
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 61125974840865 0 1 11 4 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 9168299951905 0 1 4 5 9 8 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 363619361665 0 3 2 8 9 5 4 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 509650093345 0 1 4 3 2 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 132313602065185 0 1 2 5 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 57763106785825 0 1 11 10 6 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
    · rcases e15 G with r1_7|b1_7
      · rcases e1 G with r0_3|b0_3
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 148804309389345 0 1 7 6 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
          · exact Or.inr (fast10 95146531359265 0 1 5 4 11 10 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
        · rcases e58 G with r9_10|b9_10
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 113903338017825 0 1 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 94560268364065 0 1 5 4 11 10 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 7112554162465 0 1 4 5 6 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
      · rcases e58 G with r9_10|b9_10
        · rcases e45 G with r5_9|b5_9
          · rcases e29 G with r3_5|b3_5
            · rcases e39 G with r4_9|b4_9
              · rcases e49 G with r6_9|b6_9
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 167432406896640 3 5 4 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_3 G r3_11))
                  · exact Or.inr (fast10 94598923029025 0 1 5 4 11 10 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_0 G b0_2))
                · exact Or.inr (fast10 95146531359265 0 1 5 4 11 10 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
              · exact Or.inr (fast10 111639957801505 0 1 7 6 10 11 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
            · exact Or.inr (fast10 111051555707425 0 1 7 6 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 92947445320225 0 1 6 10 11 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
        · exact Or.inr (fast10 113838163036705 0 1 6 5 4 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
  · exact Or.inr (fast10 130330870876705 0 1 4 5 6 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))

theorem b910_720 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (b5_6 : G.blue 5 6) (r7_9 : G.red 7 9) (b1_2 : G.blue 1 2) (b1_6 : G.blue 1 6) (b2_4 : G.blue 2 4) (b0_9 : G.blue 0 9) (r3_4 : G.red 3 4) (r5_11 : G.red 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e52 G with r7_8|b7_8
  · rcases e50 G with r6_10|b6_10
    · exact Or.inl (fast9 78719606722560 3 4 5 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
    · rcases e57 G with r8_11|b8_11
      · rcases e22 G with r2_6|b2_6
        · exact Or.inl (fast9 88470039240960 2 3 4 5 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
        · rcases e44 G with r5_8|b5_8
          · rcases e4 G with r0_6|b0_6
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 123516968189985 0 1 4 3 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 130041023442945 0 4 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3318018895905 0 1 10 8 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 509110136865 0 1 3 4 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 53285662770465 0 1 11 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 95148293955840 2 3 4 5 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_2 G r2_8))
                          · exact Or.inr (fast10 94560023360065 0 2 3 1 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 52808928018465 0 1 11 3 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 57900544755745 0 1 11 10 6 5 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 113610619224865 0 1 2 8 9 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 151068768149760 2 3 4 5 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_2 G r2_10))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 76512815616000 3 4 5 11 10 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_3 G r3_9))
                · rcases e19 G with r1_11|b1_11
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 53358801272865 0 1 11 3 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e58 G with r9_10|b9_10
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 53220290936865 0 1 11 3 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 53211433562145 0 1 11 7 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 132578496614400 3 4 5 8 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9))
                              · exact Or.inr (fast10 130468359177505 0 1 5 4 2 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 7115304600865 0 1 5 4 2 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 130330953778465 0 1 5 4 2 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                  · exact Or.inr (fast10 57900596069665 0 1 11 10 2 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e19 G with r1_11|b1_11
            · rcases e27 G with r2_11|b2_11
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 53221238264865 0 1 11 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 53211433562145 0 1 11 7 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 57682753585185 0 1 11 10 7 8 9 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_0 G r0_4))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 62017448727585 0 1 11 2 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                          · rcases e11 G with r1_3|b1_3
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 98373541573665 0 1 3 2 11 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 78719858380800 3 4 5 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 98373545959680 2 3 4 5 11 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                  · exact Or.inr (fast10 93084935717665 0 1 2 10 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 726445545025 0 7 6 1 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 151140072424225 0 1 2 4 5 8 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 98373545959680 2 3 4 5 11 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                        · exact Or.inr (fast10 5125347672865 0 1 2 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 167814947406625 0 1 2 4 5 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
              · exact Or.inr (fast10 76592261301025 0 1 2 11 10 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 57900546852385 0 1 11 10 6 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 149160025391905 0 1 2 4 5 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
  · rcases e26 G with r2_10|b2_10
    · exact Or.inl (fast9 98373545959680 2 3 4 5 11 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_9 (r9_8 G) r8_10 (r10_2 G r2_10))
    · rcases e50 G with r6_10|b6_10
      · exact Or.inl (fast9 78719606722560 3 4 5 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
      · exact Or.inr (fast10 7325187573025 0 1 5 4 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_721 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (b5_6 : G.blue 5 6) (r7_9 : G.red 7 9) (b1_2 : G.blue 1 2) (b1_6 : G.blue 1 6) (b2_4 : G.blue 2 4) (b0_9 : G.blue 0 9) (r3_4 : G.red 3 4) (b5_11 : G.blue 5 11) (r6_8 : G.red 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e58 G with r9_10|b9_10
  · rcases e44 G with r5_8|b5_8
    · exact Or.inl (fast9 167625681408000 3 4 5 8 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_3 G r3_11))
    · rcases e26 G with r2_10|b2_10
      · rcases e57 G with r8_11|b8_11
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 10476872474880 2 3 4 5 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_2 G r2_10))
          · rcases e11 G with r1_3|b1_3
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 6006662771745 0 1 3 2 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 5942489920545 0 1 3 2 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 163855267279905 0 1 3 2 10 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e40 G with r4_10|b4_10
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 8131255476480 2 3 7 6 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 10275294224640 2 3 4 5 9 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_2 G r2_10))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 7723518799905 0 1 3 7 6 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 163099355320320 3 5 4 10 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_3 G r3_11))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 9304057393185 0 1 3 7 6 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 150939478728960 2 3 4 9 7 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_2 G r2_10))
                                      · exact Or.inr (fast10 509647274785 0 1 2 3 5 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 727583310625 0 1 2 3 5 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 436634927905 0 1 2 3 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 93013539824400 1 3 2 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                        · exact Or.inr (fast10 186042537213985 0 1 9 8 5 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 111053517636385 0 1 2 3 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 727837914145 0 1 3 2 4 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e54 G with r7_10|b7_10
          · rcases e23 G with r2_7|b2_7
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 10275294224640 2 3 4 5 9 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_2 G r2_10))
              · rcases e5 G with r0_7|b0_7
                · rcases e50 G with r6_10|b6_10
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 111066042365985 0 1 8 6 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_0 G r0_7))
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 6835843122465 0 1 9 3 2 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 10476870385920 2 5 4 3 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_2 G r2_10))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 59406242825505 0 1 11 3 2 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 6079899705600 2 3 4 5 10 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 6079895319585 0 1 3 2 10 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                · exact Or.inr (fast10 149159925855265 0 1 3 2 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 149159922656545 0 1 5 4 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 149160025391905 0 1 2 4 5 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                · rcases e34 G with r3_10|b3_10
                  · rcases e18 G with r1_10|b1_10
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 3815692588065 0 1 10 2 3 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 113839450371105 0 1 3 2 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167157275046945 0 1 3 2 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 8110250406945 0 1 3 2 7 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 r9_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 8131255476480 2 3 7 6 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 8827601237025 0 1 3 2 7 6 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 10476872474640 1 3 4 5 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_1 G r1_10))
                                        · rcases e8 G with r0_10|b0_10
                                          · exact Or.inl (fast9 10476868088865 0 1 3 2 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                          · rcases e39 G with r4_9|b4_9
                                            · exact Or.inl (fast9 10403568952080 1 3 2 7 6 8 9 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_1 G r1_10))
                                            · exact Or.inr (fast10 169841347919905 0 1 5 7 6 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 149160025391905 0 1 2 4 5 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 113548889423905 0 1 5 9 8 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 726445545025 0 7 6 1 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 74103913971745 0 1 10 11 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 111053517636385 0 1 2 3 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 141464503190305 0 1 2 7 6 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 149161613984545 0 1 2 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
      · rcases e15 G with r1_7|b1_7
        · rcases e51 G with r6_11|b6_11
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 148868733898785 0 1 7 6 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
            · rcases e23 G with r2_7|b2_7
              · rcases e57 G with r8_11|b8_11
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 128671184789760 2 3 4 5 10 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 434674102305 0 1 7 6 8 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 141109393301760 2 3 4 5 9 8 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_7 G r7_11) (r7_2 G r2_7))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 129764719951905 0 1 7 6 8 10 11 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_0 G r0_4))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 167633734471680 3 4 5 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 76311234289920 2 3 4 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7))
                              · exact Or.inr (fast10 131942556543265 0 1 5 7 6 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 5126166545185 0 1 2 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 131967221016865 0 1 6 4 5 8 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 130469354013985 0 1 6 7 2 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 93084935717665 0 1 2 10 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e59 G with r9_11|b9_11
          · rcases e11 G with r1_3|b1_3
            · rcases e24 G with r2_8|b2_8
              · rcases e51 G with r6_11|b6_11
                · rcases e54 G with r7_10|b7_10
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 141173310108705 0 1 3 2 8 9 7 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_6 G r6_11) (r6_0 G r0_6))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 129232885981440 2 3 4 5 10 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_7 G r7_10) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 158902884774945 0 1 3 2 8 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 123735160070400 2 3 4 5 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 132325262434560 2 3 4 5 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 128133202387200 2 3 4 10 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                                · exact Or.inr (fast10 130469102682145 0 1 7 6 4 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 727010674465 0 1 5 7 6 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 5125347672865 0 1 2 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 93084935717665 0 1 2 10 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 113975602972705 0 1 6 4 5 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 727301173825 0 2 3 1 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 151139954985505 0 1 6 4 5 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
  · rcases e23 G with r2_7|b2_7
    · rcases e5 G with r0_7|b0_7
      · rcases e24 G with r2_8|b2_8
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 73699893990945 0 1 10 11 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 111091346776320 2 3 4 5 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_2 G r2_8))
            · rcases e52 G with r7_8|b7_8
              · rcases e32 G with r3_8|b3_8
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 148462255686945 0 1 4 3 2 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 148462257784065 0 5 4 3 2 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57198629647905 0 1 11 10 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 148668413920545 0 1 9 3 2 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 132325262434560 2 3 4 5 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 131981746848000 2 5 4 3 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                              · rcases e11 G with r1_3|b1_3
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 129766397064225 0 1 3 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e43 G with r5_7|b5_7
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 131981666168865 0 1 3 4 5 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 132602926465825 0 1 2 4 5 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 151322021331745 0 1 2 4 5 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 129766401450240 2 3 4 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                                    · exact Or.inr (fast10 151320411845665 0 1 3 2 4 5 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e43 G with r5_7|b5_7
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 131981497278720 2 3 4 5 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                        · exact Or.inr (fast10 151320411845665 0 1 3 2 4 5 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 727837914145 0 1 3 2 4 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 10585070973985 0 1 3 2 4 5 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_0 G b0_9))
                      · exact Or.inr (fast10 151320379409185 0 1 2 3 6 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                · exact Or.inr (fast10 7112521718305 0 1 6 4 5 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 8131506145825 0 1 6 7 8 9 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
        · exact Or.inr (fast10 113838164019745 0 1 6 4 5 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
      · rcases e32 G with r3_8|b3_8
        · rcases e16 G with r1_8|b1_8
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 14304179745 0 1 8 6 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
            · rcases e27 G with r2_11|b2_11
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150647387223585 0 1 8 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e34 G with r3_10|b3_10
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 111065857804065 0 1 8 3 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 167157277344000 2 5 4 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 167501044588800 2 3 4 5 9 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 163855271665920 2 3 4 5 10 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_2 G r2_11))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 131955689559585 0 1 8 6 7 2 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 167157279432960 2 3 4 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_2 G r2_11))
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 150987008394000 1 8 2 3 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
                                      · exact Or.inr (fast10 73669012924705 0 1 10 11 5 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 6960690234145 0 1 2 8 9 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 148849227465505 0 1 2 4 5 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 11649936524065 0 1 2 4 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 111053517636385 0 1 2 3 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e52 G with r7_8|b7_8
                · rcases e44 G with r5_8|b5_8
                  · rcases e30 G with r3_6|b3_6
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 148453721514240 2 3 6 8 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 31516603425 0 1 3 2 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150660747374625 0 1 3 4 5 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 111688346112000 3 4 5 8 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_3 G r3_9))
                              · exact Or.inr (fast10 113802294330145 0 1 2 4 5 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 129745216156705 0 1 3 2 4 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 151320379409185 0 1 2 3 6 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                  · exact Or.inr (fast10 76311527686945 0 1 2 11 10 9 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 113840798040865 0 1 2 4 5 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
          · exact Or.inr (fast10 111341280428065 0 1 8 9 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 95073450629665 0 1 6 5 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 151321453134625 0 1 2 7 6 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))

theorem b910_722 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (_r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (b5_6 : G.blue 5 6) (r7_9 : G.red 7 9) (b1_2 : G.blue 1 2) (b1_6 : G.blue 1 6) (b2_4 : G.blue 2 4) (b0_9 : G.blue 0 9) (r3_4 : G.red 3 4) (b5_11 : G.blue 5 11) (b6_8 : G.blue 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · rcases e18 G with r1_10|b1_10
    · rcases e50 G with r6_10|b6_10
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 3712271020065 0 1 10 6 7 9 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_3 G r3_9) r3_4 (r4_5 G) (r5_0 G r0_5))
        · rcases e27 G with r2_11|b2_11
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 109441940735265 0 1 10 3 2 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e59 G with r9_11|b9_11
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 109334985983265 0 1 10 3 2 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 164950488326400 2 3 4 5 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 165507722584320 2 3 4 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 126857563379745 0 1 10 6 7 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 r9_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 727868384065 0 3 2 1 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 164336190562560 2 3 4 5 10 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) r7_11 (r11_2 G r2_11))
                · exact Or.inr (fast10 113610534226465 0 1 6 8 9 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
          · rcases e1 G with r0_3|b0_3
            · rcases e52 G with r7_8|b7_8
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 3712268931105 0 1 10 6 7 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                · rcases e37 G with r4_7|b4_7
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 3325721874465 0 1 10 6 7 8 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 3299951941665 0 1 10 6 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 3879970639905 0 1 10 5 4 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                          · exact Or.inr (fast10 76592292758305 0 1 2 11 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 76555235099425 0 1 2 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 71096612553505 0 1 2 11 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 71096864211745 0 1 2 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e54 G with r7_10|b7_10
              · rcases e58 G with r9_10|b9_10
                · rcases e52 G with r7_8|b7_8
                  · rcases e46 G with r5_10|b5_10
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 163309239275520 3 4 5 10 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_3 G r3_11))
                      · exact Or.inr (fast10 141244381833505 0 1 5 4 6 8 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 76592292758305 0 1 2 11 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 71096864211745 0 1 2 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 76308829242145 0 1 2 11 10 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 148435767699745 0 1 5 4 6 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 113975686857505 0 1 2 4 5 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e32 G with r3_8|b3_8
      · rcases e5 G with r0_7|b0_7
        · rcases e26 G with r2_10|b2_10
          · rcases e25 G with r2_9|b2_9
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 59955864421665 0 1 11 3 2 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
              · rcases e30 G with r3_6|b3_6
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 148668413924385 0 1 9 2 3 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 148724248503585 0 1 8 9 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 10331414012160 2 3 4 5 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_2 G r2_10))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 10412697534720 2 5 4 3 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 8068498732065 0 1 3 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 8350863663360 2 3 4 5 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                · exact Or.inr (fast10 727869371425 0 1 3 2 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 95285866922785 0 1 2 5 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 113975686857505 0 1 2 4 5 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 53502546376225 0 1 11 5 4 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 74320237169185 0 1 10 11 5 4 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
          · exact Or.inr (fast10 93084967174945 0 1 2 10 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e59 G with r9_11|b9_11
          · rcases e38 G with r4_8|b4_8
            · rcases e26 G with r2_10|b2_10
              · rcases e30 G with r3_6|b3_6
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 88404445896960 2 3 6 7 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 150785396855040 2 9 8 4 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                    · exact Or.inr (fast10 74185515730465 0 1 10 11 5 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 73670120081185 0 1 10 11 5 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 93084967174945 0 1 2 10 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 111777118945345 0 7 6 1 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 106071353197345 0 1 2 4 5 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 74393134204705 0 1 10 11 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 111776665453345 0 1 2 3 10 11 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_6 b6_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_723 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (b5_6 : G.blue 5 6) (r7_9 : G.red 7 9) (b1_2 : G.blue 1 2) (b1_6 : G.blue 1 6) (b2_4 : G.blue 2 4) (b0_9 : G.blue 0 9) (b3_4 : G.blue 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e52 G with r7_8|b7_8
  · rcases e26 G with r2_10|b2_10
    · rcases e43 G with r5_7|b5_7
      · rcases e57 G with r8_11|b8_11
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 151076284473600 2 3 7 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 150857780240640 2 3 9 8 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10))
            · rcases e5 G with r0_7|b0_7
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 129985306182945 0 1 9 3 2 10 11 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_0 G r0_7))
                · rcases e48 G with r6_8|b6_8
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 3743466673185 0 1 10 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 10128698384640 2 3 9 7 6 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_2 G r2_10))
                        · rcases e59 G with r9_11|b9_11
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 146744268567585 0 1 3 2 10 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 141173700390945 0 1 4 5 8 9 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 59406242825505 0 1 11 3 2 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 150870731792640 2 3 9 6 7 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) r5_8 r8_11 (r11_10 G) (r10_2 G r2_10))
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 151140709966080 2 3 7 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                                      · rcases e32 G with r3_8|b3_8
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 151141059928320 2 3 5 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                                          · exact Or.inr (fast10 73669015869985 0 1 10 11 4 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 516842363425 0 1 5 4 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 113939191251745 0 1 2 3 4 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 6079895319585 0 1 3 2 10 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 589757117985 0 1 4 5 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 61613033932065 0 1 11 3 2 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 113289291912225 0 1 7 2 3 11 10 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_0 G r0_8))
                                        · rcases e38 G with r4_8|b4_8
                                          · exact Or.inl (fast9 150870395592960 2 3 9 7 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_2 G r2_10))
                                          · exact Or.inr (fast10 727300190785 0 2 3 1 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 149095500362305 0 2 3 1 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 167814126568225 0 1 2 7 6 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                            · exact Or.inr (fast10 167813086266145 0 1 2 3 4 5 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167487131903745 0 7 6 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 186324276753025 0 2 3 4 5 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 144480820810785 0 1 10 2 3 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 98081892737280 2 3 9 8 11 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_5 G r5_11) r5_7 (r7_6 G) r6_10 (r10_2 G r2_10))
                          · exact Or.inr (fast10 113975681696545 0 1 2 3 4 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e22 G with r2_6|b2_6
                            · rcases e50 G with r6_10|b6_10
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 9086389212705 0 1 8 9 3 2 6 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 r6_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                · exact Or.inr (fast10 113975552651905 0 2 3 4 5 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10) b1_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 113975681696545 0 1 2 3 4 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 74393263105825 0 1 10 11 4 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 111776658572065 0 1 2 3 10 11 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 95285862990625 0 1 2 4 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e16 G with r1_8|b1_8
                · rcases e50 G with r6_10|b6_10
                  · rcases e44 G with r5_8|b5_8
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 132230919770145 0 1 8 9 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 7710913370145 0 1 8 5 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 148679962272000 2 3 9 7 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167140380398625 0 1 8 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 76113103560960 2 3 9 11 10 6 7 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_8 (r8_2 G r2_8))
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 150870395592960 2 3 9 7 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_2 G r2_10))
                                    · rcases e54 G with r7_10|b7_10
                                      · rcases e18 G with r1_10|b1_10
                                        · rcases e2 G with r0_4|b0_4
                                          · exact Or.inl (fast9 427089810465 0 1 8 2 3 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 150664234817040 1 4 5 7 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_1 G r1_10))
                                            · rcases e3 G with r0_5|b0_5
                                              · exact Or.inl (fast9 113264739505185 0 1 8 2 3 11 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_0 G r0_5))
                                              · rcases e34 G with r3_10|b3_10
                                                · rcases e6 G with r0_8|b0_8
                                                  · exact Or.inl (fast9 109441940739105 0 1 10 2 3 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
                                                  · exact Or.inr (fast10 149095500358465 0 3 2 1 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                                · exact Or.inr (fast10 111053518619425 0 1 2 3 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 74039490445345 0 1 10 11 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 185819736654625 0 1 2 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 436635910945 0 1 2 3 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 363620344705 0 3 2 8 9 4 5 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 445225714465 0 1 2 3 4 9 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e29 G with r3_5|b3_5
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 105842767122465 0 1 8 9 3 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 129757555475745 0 1 8 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 151141059928320 2 3 5 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                              · exact Or.inr (fast10 167813086266145 0 1 2 3 4 5 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                            · exact Or.inr (fast10 113975681696545 0 1 2 3 4 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 131944236335905 0 1 2 3 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 436635910945 0 1 2 3 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 726441224065 0 7 6 5 4 3 2 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_1 G b1_2) b1_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e50 G with r6_10|b6_10
          · rcases e40 G with r4_10|b4_10
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 7921372504320 2 3 9 8 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
              · rcases e54 G with r7_10|b7_10
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 162880064655360 3 9 8 10 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_3 G r3_11))
                  · exact Or.inr (fast10 141463461905185 0 1 2 3 4 5 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 149161613984545 0 1 2 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
            · rcases e22 G with r2_6|b2_6
              · rcases e5 G with r0_7|b0_7
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 148642744780065 0 1 9 3 2 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 132286757740800 2 3 5 4 9 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 98373544976640 2 3 5 4 11 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 131964635193600 2 3 5 4 8 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 8798630794785 0 1 4 5 3 2 6 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 r6_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 148436589626625 0 4 5 3 2 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 148804664828160 2 3 5 7 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
                                    · exact Or.inr (fast10 141463461905185 0 1 2 3 4 5 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 149161613984545 0 1 2 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 149159925859105 0 1 2 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 149159924876065 0 1 2 3 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 149160512061505 0 7 6 1 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 149159991968545 0 1 2 6 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 149160020230945 0 1 2 3 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
      · rcases e16 G with r1_8|b1_8
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167483323475745 0 1 8 7 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) r7_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e50 G with r6_10|b6_10
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 132230919770145 0 1 8 9 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
              · rcases e46 G with r5_10|b5_10
                · rcases e24 G with r2_8|b2_8
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 6843048403200 2 3 9 7 6 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_2 G r2_8))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 7985787082785 0 1 8 9 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 727551845185 0 3 2 1 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 727010670625 0 1 5 7 6 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 185819453539105 0 1 2 3 4 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 185819484996385 0 1 2 3 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 727583044225 0 2 3 4 5 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_1 G b1_6) b1_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e57 G with r8_11|b8_11
      · rcases e59 G with r9_11|b9_11
        · rcases e44 G with r5_8|b5_8
          · rcases e51 G with r6_11|b6_11
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 113491382903040 2 3 9 7 6 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_2 G r2_5))
              · rcases e9 G with r0_11|b0_11
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 158765617999905 0 1 4 5 8 9 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_7 r7_11 (r11_0 G r0_11))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 158692468219905 0 4 5 8 9 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 94597535965440 2 3 7 6 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_2 G r2_8))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 167431515428385 0 1 7 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e58 G with r9_10|b9_10
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 92605409337600 2 3 9 10 11 7 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_2 G r2_8))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 167629889221665 0 1 3 2 8 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_7 G r7_8) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 111365020197120 2 3 7 9 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_2 G r2_8))
                                      · exact Or.inr (fast10 111053232550945 0 1 3 2 10 11 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 727834965025 0 1 3 2 5 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_6 (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 10583677499425 0 1 7 6 5 4 3 2 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_0 G b0_9))
                            · exact Or.inr (fast10 7322974127905 0 1 6 5 4 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 158699854774305 0 1 7 3 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 113975601989665 0 1 6 5 4 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 726727555105 0 1 7 6 5 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e15 G with r1_7|b1_7
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 88404126154785 0 1 7 3 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 141245256311040 2 3 7 4 5 8 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_2 G r2_6))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 70615260668160 2 3 9 11 6 7 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_2 G r2_8))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 167294401843200 3 9 6 7 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_3 G r3_11))
                              · exact Or.inr (fast10 186259934021665 0 1 5 4 6 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 185819736654625 0 1 2 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 185818877949985 0 1 5 6 7 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 185818343176225 0 1 7 6 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e5 G with r0_7|b0_7
              · rcases e24 G with r2_8|b2_8
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 573650990625 0 1 4 5 8 2 3 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_0 G r0_7))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74249515587105 0 1 10 11 3 2 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e58 G with r9_10|b9_10
                        · rcases e38 G with r4_8|b4_8
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 111356432359680 2 3 7 9 10 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 92605408354560 2 3 9 10 11 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_2 G r2_8))
                              · exact Or.inr (fast10 73668981463585 0 1 10 11 6 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 93084934734625 0 1 2 10 11 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 151320411849505 0 1 2 3 4 5 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                      · exact Or.inr (fast10 130468355982625 0 1 4 3 2 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 113975634429985 0 1 5 4 6 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 148436908529185 0 1 5 4 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
          · rcases e37 G with r4_7|b4_7
            · rcases e19 G with r1_11|b1_11
              · rcases e5 G with r0_7|b0_7
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 53053859845665 0 1 11 9 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 57610812291105 0 1 11 10 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_0 G r0_7))
                    · exact Or.inr (fast10 726982419745 0 1 6 7 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 726445548865 0 7 6 1 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 57900462990625 0 1 11 10 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 727586259745 0 1 2 3 4 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 167813017069345 0 1 6 5 4 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
      · exact Or.inr (fast10 149159922652705 0 1 5 4 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 728121033505 0 1 2 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_724 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (b5_6 : G.blue 5 6) (b7_9 : G.blue 7 9) (r2_10 : G.red 2 10) (r0_8 : G.red 0 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e14 G with r1_6|b1_6
  · exact Or.inl (fast9 96796802049825 0 1 6 7 11 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
  · rcases e4 G with r0_6|b0_6
    · exact Or.inl (fast9 76455551727105 0 6 7 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
    · rcases e28 G with r3_4|b3_4
      · rcases e15 G with r1_7|b1_7
        · exact Or.inl (fast9 76455518172705 0 1 7 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
        · rcases e10 G with r1_2|b1_2
          · exact Or.inl (fast9 92948997894945 0 1 2 10 11 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e38 G with r4_8|b4_8
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 150858316980480 2 3 9 8 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10))
              · rcases e41 G with r4_11|b4_11
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 150995850174720 2 3 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 76454715160065 0 5 4 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 130330782811425 0 1 4 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 80634530177280 2 3 7 11 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_2 G r2_10))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e44 G with r5_8|b5_8
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 123581396885760 2 3 4 5 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 115472213418240 2 3 4 5 8 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 r8_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_2 G r2_10))
                                    · rcases e16 G with r1_8|b1_8
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 148449370854945 0 1 8 4 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                        · rcases e9 G with r0_11|b0_11
                                          · exact Or.inl (fast9 167138656872225 0 1 8 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e11 G with r1_3|b1_3
                                            · exact Or.inl (fast9 111089337971745 0 1 3 2 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_0 G r0_8))
                                            · exact Or.inr (fast10 185819484992065 0 2 3 1 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 97892026425600 2 3 6 7 11 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 r8_10 (r10_2 G r2_10))
                                        · exact Or.inr (fast10 289245993505 0 1 8 9 7 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 88404445896960 2 3 6 7 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 61612463515425 0 1 11 7 6 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 150785396855040 2 9 8 4 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                                        · exact Or.inr (fast10 57795350497825 0 1 11 10 5 4 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 435809393185 0 1 4 5 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 111633083072545 0 1 4 5 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e46 G with r5_10|b5_10
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 115463023960320 2 3 8 6 7 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_2 G r2_10))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 109440066220065 0 1 10 5 4 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 150995751624960 2 5 4 8 9 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                                  · exact Or.inr (fast10 74012614461985 0 1 10 11 9 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                            · rcases e24 G with r2_8|b2_8
                              · rcases e29 G with r3_5|b3_5
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 150643667063040 2 8 4 5 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                                  · exact Or.inr (fast10 151115834344225 0 1 2 3 6 7 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                · exact Or.inr (fast10 130294716842785 0 1 2 3 5 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 113610651665185 0 1 2 8 9 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 111531856053025 0 1 2 3 10 11 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 435847512865 0 1 2 3 8 9 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                · rcases e34 G with r3_10|b3_10
                  · rcases e18 G with r1_10|b1_10
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 3888673477665 0 1 10 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 73707283832865 0 1 10 11 7 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 127033858348065 0 1 10 2 3 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 123697647469345 0 1 2 3 5 4 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e25 G with r2_9|b2_9
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 150785301438720 2 9 8 4 5 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                          · exact Or.inr (fast10 73669267528225 0 1 10 11 4 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 74288025897505 0 1 10 11 4 5 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_0 G b0_2))
                      · exact Or.inr (fast10 435847512865 0 1 2 3 8 9 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 111053266961185 0 1 2 3 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e47 G with r5_11|b5_11
              · rcases e30 G with r3_6|b3_6
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 131981744750625 0 1 4 3 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 130330784908545 0 5 4 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 113838113697825 0 1 3 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e9 G with r0_11|b0_11
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 123735328960545 0 1 3 4 5 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 61611310409505 0 1 11 5 4 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 57546564370465 0 1 11 10 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 186398163730465 0 1 7 6 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 76280643519265 0 1 2 11 10 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 582409925185 0 2 3 1 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e8 G with r0_10|b0_10
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 78719005102080 3 6 7 11 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 131981746848000 2 5 4 3 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                              · exact Or.inr (fast10 130294716105505 0 1 2 5 4 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 113610652648225 0 1 2 8 9 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 169905489313825 0 1 7 6 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 111566238860065 0 1 2 3 10 11 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_0 G b0_6))
                · exact Or.inr (fast10 435808410145 0 1 5 4 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · rcases e18 G with r1_10|b1_10
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 109441470984225 0 1 10 6 7 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (fast10 150930426560545 0 1 7 9 8 4 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                · exact Or.inr (fast10 74249688973345 0 1 10 11 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
      · rcases e44 G with r5_8|b5_8
        · rcases e58 G with r9_10|b9_10
          · rcases e16 G with r1_8|b1_8
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 76309498241280 2 3 7 11 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 150858315997440 2 3 9 8 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 61062623811105 0 1 11 7 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e24 G with r2_8|b2_8
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 8121792156705 0 1 8 2 3 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 6085973079585 0 1 4 5 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 10265853108480 2 3 7 6 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_2 G r2_10))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 80634530177280 2 3 7 11 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_2 G r2_10))
                                · exact Or.inr (fast10 53052886784545 0 1 11 9 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 443794627105 0 1 5 6 7 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 582407706145 0 1 5 4 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 57176590162465 0 1 11 10 5 6 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 289213553185 0 1 8 9 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · rcases e19 G with r1_11|b1_11
            · rcases e41 G with r4_11|b4_11
              · rcases e24 G with r2_8|b2_8
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 53228687357985 0 1 11 7 6 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_0 G r0_8))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 96795682367265 0 1 4 5 11 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 53366126310945 0 1 11 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 59413440264225 0 1 11 7 6 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                            · rcases e16 G with r1_8|b1_8
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 123159806825505 0 1 8 2 3 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                · rcases e9 G with r0_11|b0_11
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 158344178783265 0 1 8 2 3 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 164939636954145 0 1 8 2 3 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 6941799127585 0 1 6 7 9 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 b9_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 186369200833825 0 1 4 3 2 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 289213553185 0 1 8 9 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 9278828288545 0 1 4 5 6 7 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 b9_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 111325610547745 0 1 6 9 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 582407706145 0 1 5 4 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 130087094098465 0 1 6 7 9 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 57519930645025 0 1 11 10 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 362509015585 0 1 5 8 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_725 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (b5_6 : G.blue 5 6) (b7_9 : G.blue 7 9) (r2_10 : G.red 2 10) (b0_8 : G.blue 0 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e11 G with r1_3|b1_3
  · rcases e28 G with r3_4|b3_4
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 130041023311905 0 1 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
      · rcases e41 G with r4_11|b4_11
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 130038734794785 0 1 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 80781187948800 2 3 4 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 80780556837120 2 3 7 11 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10))
              · rcases e19 G with r1_11|b1_11
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 61125974840865 0 1 11 4 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 148460997783585 0 1 3 7 6 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 94589147492385 0 1 3 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 111052562445345 0 1 3 2 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 146741853238305 0 1 3 2 10 8 9 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_4 G r4_11) (r4_0 G r0_4))
                              · rcases e34 G with r3_10|b3_10
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 144478405481505 0 1 10 2 3 9 8 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 74055564132385 0 1 10 11 9 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 132353799526945 0 1 5 4 6 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e30 G with r3_6|b3_6
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 144038003561505 0 1 10 2 3 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                · exact Or.inr (fast10 74378505551905 0 1 10 11 8 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 60842515709985 0 1 11 3 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                · exact Or.inr (fast10 92865920277025 0 1 5 10 11 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 131967252470305 0 1 5 4 6 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e54 G with r7_10|b7_10
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 97891774767360 2 3 7 6 11 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_8 r8_10 (r10_2 G r2_10))
                          · rcases e57 G with r8_11|b8_11
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 133076713939200 2 3 4 5 7 6 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 128671180403745 0 1 3 2 10 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 165225110188560 1 2 3 9 8 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_1 G r1_11))
                                  · rcases e32 G with r3_8|b3_8
                                    · rcases e29 G with r3_5|b3_5
                                      · exact Or.inl (fast9 78719857397760 3 5 4 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                                      · exact Or.inr (fast10 663695541025 0 1 2 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 711226508065 0 1 2 3 8 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 78718754426880 3 7 6 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                              · exact Or.inr (fast10 92868085153825 0 1 5 10 11 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 129766397064225 0 1 3 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 163161521464080 1 3 2 10 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_1 G r1_11))
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 133075273335585 0 1 2 3 4 5 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                                      · rcases e17 G with r1_9|b1_9
                                        · exact Or.inl (fast9 113902538207760 1 2 3 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 167568152482320 1 2 5 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                                          · rcases e32 G with r3_8|b3_8
                                            · rcases e27 G with r2_11|b2_11
                                              · rcases e34 G with r3_10|b3_10
                                                · rcases e43 G with r5_7|b5_7
                                                  · exact Or.inl (fast9 73668981461520 1 2 10 11 6 7 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_1 G r1_3))
                                                  · rcases e9 G with r0_11|b0_11
                                                    · exact Or.inl (fast9 158690460525345 0 1 2 8 9 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                                                    · exact Or.inr (fast10 186034484019265 0 8 9 1 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 7260511163425 0 1 5 2 3 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 95221441365025 0 1 5 2 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 509645181985 0 1 5 2 3 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                                    · rcases e32 G with r3_8|b3_8
                                      · rcases e30 G with r3_6|b3_6
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 133076713939200 2 3 4 5 7 6 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10))
                                          · rcases e34 G with r3_10|b3_10
                                            · rcases e29 G with r3_5|b3_5
                                              · rcases e37 G with r4_7|b4_7
                                                · exact Or.inl (fast9 133076712956160 2 3 5 4 7 6 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10))
                                                · rcases e8 G with r0_10|b0_10
                                                  · exact Or.inl (fast9 62706528053025 0 1 11 4 5 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                                                  · rcases e1 G with r0_3|b0_3
                                                    · rcases e17 G with r1_9|b1_9
                                                      · exact Or.inl (fast9 129965710939425 0 1 9 8 2 10 11 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_0 G r0_3))
                                                      · rcases e27 G with r2_11|b2_11
                                                        · rcases e12 G with r1_4|b1_4
                                                          · exact Or.inl (fast9 88540755236385 0 1 4 5 11 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                                          · rcases e59 G with r9_11|b9_11
                                                            · rcases e15 G with r1_7|b1_7
                                                              · exact Or.inl (fast9 88541623260705 0 1 7 6 11 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                                              · rcases e9 G with r0_11|b0_11
                                                                · rcases e14 G with r1_6|b1_6
                                                                  · exact Or.inl (fast9 165506615100705 0 1 6 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                  · rcases e50 G with r6_10|b6_10
                                                                    · exact Or.inl (fast9 164950483940385 0 1 3 2 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                                                    · rcases e20 G with r2_4|b2_4
                                                                      · exact Or.inl (fast9 158909499520545 0 1 3 5 4 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                                      · rcases e46 G with r5_10|b5_10
                                                                        · exact Or.inl (fast9 164948226880545 0 1 3 2 8 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                                        · exact Or.inr (fast10 7260765160225 0 1 2 4 5 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                                                · exact Or.inr (fast10 186034485002305 0 8 9 1 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                            · exact Or.inr (fast10 149097193603105 0 1 4 5 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                                        · exact Or.inr (fast10 76529346741025 0 1 2 11 10 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 663695532865 0 3 2 1 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 663695541025 0 1 2 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 6160601596705 0 1 2 3 10 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 663693190465 0 4 5 1 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 436635910945 0 1 2 3 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 149161617129505 0 1 5 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e16 G with r1_8|b1_8
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 111069742310160 1 3 2 8 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_1 G r1_4))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 129968008865040 1 3 9 8 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                                      · exact Or.inr (fast10 113913325944865 0 1 6 4 5 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 113539764846625 0 1 8 9 5 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                · exact Or.inr (fast10 95221442609185 0 1 4 5 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e34 G with r3_10|b3_10
                              · rcases e59 G with r9_11|b9_11
                                · rcases e9 G with r0_11|b0_11
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 163855267279905 0 1 3 2 10 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 165223105769505 0 1 3 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 6087700122145 0 1 5 4 10 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 76456444037665 0 1 5 11 10 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 186107498463745 0 2 8 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 149097192620065 0 1 5 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 7741229009185 0 1 5 4 6 7 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 148478717331745 0 1 5 4 6 7 10 11 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_0 G b0_8))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e46 G with r5_10|b5_10
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 93013543096320 3 4 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 146237469176865 0 1 3 2 10 5 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 78719006085120 3 6 7 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 165141500413200 1 8 9 3 2 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_1 G r1_11))
                                  · exact Or.inr (fast10 443801023105 0 2 3 6 7 9 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8) b1_5 (b5_4 G) (b4_0 G b0_4))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e16 G with r1_8|b1_8
                              · rcases e30 G with r3_6|b3_6
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 131981179756560 1 3 6 7 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 148732838426145 0 1 3 9 8 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                      · rcases e29 G with r3_5|b3_5
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 167495138027280 1 3 5 4 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_1 G r1_11))
                                          · rcases e18 G with r1_10|b1_10
                                            · rcases e37 G with r4_7|b4_7
                                              · exact Or.inl (fast9 150643567641360 1 8 2 3 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_1 G r1_10))
                                              · exact Or.inr (fast10 93022385078305 0 1 5 10 11 6 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) b4_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 74330943127585 0 1 10 11 6 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 111714368500225 0 2 3 5 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 92949370112545 0 1 5 10 11 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                · rcases e25 G with r2_9|b2_9
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 158628182369040 1 3 2 9 8 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 r7_11 (r11_1 G r1_11))
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 141109271933985 0 1 3 2 9 8 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 123443953935120 1 3 2 9 8 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                                          · rcases e12 G with r1_4|b1_4
                                            · rcases e21 G with r2_5|b2_5
                                              · exact Or.inl (fast9 167568153453840 1 3 4 5 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                                              · rcases e8 G with r0_10|b0_10
                                                · exact Or.inl (fast9 151002460664865 0 1 3 2 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_0 G r0_10))
                                                · rcases e57 G with r8_11|b8_11
                                                  · rcases e37 G with r4_7|b4_7
                                                    · exact Or.inl (fast9 130040872903440 1 3 2 9 8 10 11 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_1 G r1_4))
                                                    · exact Or.inr (fast10 663629546785 0 1 6 3 2 5 4 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                                                  · exact Or.inr (fast10 169840290583585 0 1 5 2 3 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 111714368684065 0 1 4 5 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 435808410145 0 1 5 4 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 93020505536545 0 1 5 10 11 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 132230611075105 0 1 8 9 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 132217719265825 0 1 5 9 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · rcases e46 G with r5_10|b5_10
                  · rcases e57 G with r8_11|b8_11
                    · rcases e54 G with r7_10|b7_10
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 115471077024000 2 3 7 6 8 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 r8_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_2 G r2_10))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 128670933131520 2 3 4 5 10 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 129297306104865 0 1 3 2 10 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_7 G r7_10) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 128197881630720 3 4 5 10 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9))
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 98081492640000 2 3 9 8 11 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_2 G r2_10))
                                  · exact Or.inr (fast10 57838267727905 0 1 11 10 6 5 4 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) b4_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 57836155459105 0 1 11 10 3 2 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_5 G b5_6) b5_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 57837481295905 0 1 11 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 146460807471360 2 3 9 8 10 5 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_2 G r2_7))
                      · exact Or.inr (fast10 53139892275745 0 1 11 8 9 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                  · exact Or.inr (fast10 57838300168225 0 1 11 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e46 G with r5_10|b5_10
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 163163780812800 3 4 5 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_3 G r3_11))
            · rcases e24 G with r2_8|b2_8
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 129968008865040 1 3 9 8 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                · rcases e8 G with r0_10|b0_10
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 150656547566625 0 1 3 2 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 10476582876705 0 1 3 7 6 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 115472209032225 0 1 3 2 8 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 95221693284385 0 1 5 4 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 88470038252065 0 1 5 4 11 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · exact Or.inr (fast10 95084287885345 0 1 5 4 11 10 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) b6_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 169540704534625 0 8 9 7 6 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e50 G with r6_10|b6_10
                · rcases e19 G with r1_11|b1_11
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 78719603453985 0 1 3 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 78066777403425 0 1 3 11 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 97892622677025 0 1 3 2 11 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 96758760748065 0 1 3 2 11 7 6 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 62673329283105 0 1 11 7 6 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 80265163007265 0 1 7 11 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 297303373345 0 1 7 9 8 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 94596825905185 0 1 5 4 11 10 3 2 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_0 G b0_6))
                          · exact Or.inr (fast10 88543337907745 0 1 5 4 11 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 169614004191745 0 2 8 9 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 53366953871905 0 1 11 4 5 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                · exact Or.inr (fast10 95221693284385 0 1 5 4 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 93022670159905 0 1 5 10 11 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e14 G with r1_6|b1_6
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 8350540518945 0 1 6 7 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · rcases e57 G with r8_11|b8_11
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 130041023312400 1 2 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
            · exact Or.inr (fast10 663696524065 0 1 2 3 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 98373055045665 0 1 6 7 11 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
            · exact Or.inr (fast10 169841884659745 0 1 5 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 663695405665 0 2 3 4 5 1 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
  · exact Or.inr (fast10 663695536705 0 2 3 1 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_726 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (r3_9 : G.red 3 9) (r7_11 : G.red 7 11) (r3_11 : G.red 3 11) (b5_6 : G.blue 5 6) (b7_9 : G.blue 7 9) (b2_10 : G.blue 2 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · rcases e59 G with r9_11|b9_11
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 92786477002785 0 1 8 10 11 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
      · rcases e41 G with r4_11|b4_11
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 123434685714465 0 1 8 9 3 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
          · rcases e24 G with r2_8|b2_8
            · rcases e2 G with r0_4|b0_4
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 105567889216545 0 1 8 2 3 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 88250312650785 0 1 8 9 11 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 88248702035745 0 1 8 9 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 140768677811745 0 1 6 7 3 2 8 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 r8_11 (r11_4 G r4_11) (r4_0 G r0_4))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 148859272123425 0 1 8 2 3 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 123159806825505 0 1 8 2 3 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 130087101962785 0 1 6 7 9 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 151076887071265 0 1 5 6 7 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
              · rcases e57 G with r8_11|b8_11
                · rcases e14 G with r1_6|b1_6
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150664281871905 0 1 6 7 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 141387152512545 0 1 6 7 3 2 8 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 r8_11 (r11_9 G r9_11) (r9_0 G r0_9))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 123734557343760 1 6 7 3 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158910619080225 0 1 6 7 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 185955783112705 0 9 7 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e50 G with r6_10|b6_10
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 128669512638720 2 3 7 6 10 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) r8_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 113265132721185 0 1 8 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 61613039427840 2 3 11 4 5 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 146274580373760 2 3 7 6 10 5 4 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_8 G r8_11) (r8_2 G r2_8))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 115472209032225 0 1 3 2 8 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 111090210381840 1 3 7 6 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_1 G r1_8))
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 164950483940385 0 1 3 2 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 186187963697185 0 1 6 7 9 8 5 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 111090210382080 2 3 7 6 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_2 G r2_8))
                                    · exact Or.inr (fast10 509110531105 0 1 3 2 5 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167140380398625 0 1 8 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 186114664433665 0 6 7 9 8 4 5 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 105936249626880 2 3 7 6 9 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 r9_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_2 G r2_8))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 123370944733440 2 3 9 8 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                            · rcases e58 G with r9_10|b9_10
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 148861687452705 0 1 8 2 3 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 141377445245985 0 1 3 2 8 5 4 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 150654574605345 0 1 3 2 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 111364215877665 0 1 3 9 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_0 G r0_8))
                                        · rcases e28 G with r3_4|b3_4
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 76309498241280 2 3 7 11 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                                            · exact Or.inr (fast10 7260763063585 0 1 5 4 2 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 663693317665 0 1 5 4 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 76318088044800 2 3 7 11 10 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) r5_8 (r8_2 G r2_8))
                                      · exact Or.inr (fast10 6049304753185 0 1 3 2 10 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 655610033185 0 1 3 2 6 5 4 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e29 G with r3_5|b3_5
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 123581245919265 0 1 4 5 8 9 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
                                    · rcases e19 G with r1_11|b1_11
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 88250312527905 0 1 8 9 11 7 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 105567419338785 0 1 8 6 7 11 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 10476871485985 0 1 5 4 7 6 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_0 G b0_2))
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 106047042066465 0 1 8 5 4 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 57588945847585 0 1 11 10 2 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 6941801350945 0 1 6 7 9 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 b9_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 9278827309345 0 1 5 4 6 7 9 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e51 G with r6_11|b6_11
                            · rcases e28 G with r3_4|b3_4
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 88250848284705 0 1 8 9 11 4 5 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_0 G r0_3))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 88248700803105 0 1 8 9 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e45 G with r5_9|b5_9
                                      · exact Or.inl (fast9 123435218276385 0 1 8 9 5 4 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 94845770698785 0 1 8 9 11 10 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 105916158481185 0 1 2 8 9 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 4915147178785 0 1 2 10 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 57757015213345 0 1 11 10 2 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 362509015585 0 1 5 8 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 150995601459745 0 1 5 8 9 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                          · exact Or.inr (fast10 9158601517345 0 1 5 8 9 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 151076887071265 0 1 5 6 7 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
            · rcases e8 G with r0_10|b0_10
              · rcases e11 G with r1_3|b1_3
                · rcases e9 G with r0_11|b0_11
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 158617445094945 0 1 8 9 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 165507722391585 0 1 3 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 165223105769505 0 1 3 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 76448709740065 0 1 5 11 10 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 6079965824545 0 1 5 4 10 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_2 G b2_10) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 186261259159585 0 1 5 6 7 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 435816051745 0 1 3 2 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 11512210262305 0 1 5 4 6 7 9 8 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_0 G b0_10))
        · rcases e1 G with r0_3|b0_3
          · rcases e44 G with r5_8|b5_8
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 123581245919265 0 1 4 5 8 9 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
              · rcases e24 G with r2_8|b2_8
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 88404435965985 0 1 6 7 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 129757409021985 0 1 8 5 4 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 141027230913825 0 1 8 9 2 6 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 94862951654145 0 3 2 9 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                              · rcases e57 G with r8_11|b8_11
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 149079125664000 2 3 7 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 111355627053825 0 3 2 9 10 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e29 G with r3_5|b3_5
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 92923345539105 0 1 8 10 11 7 6 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_0 G r0_3))
                                          · rcases e17 G with r1_9|b1_9
                                            · exact Or.inl (fast9 92590913851425 0 1 9 10 11 8 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 148641396885025 0 1 9 7 6 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 129744959456545 0 1 5 3 2 10 11 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 151003584727585 0 1 6 7 9 8 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                · exact Or.inr (fast10 151076884122145 0 1 4 6 7 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                            · exact Or.inr (fast10 95041338214945 0 1 5 4 11 10 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                        · exact Or.inr (fast10 517095004705 0 1 4 5 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 95110342903585 0 1 5 4 11 10 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 76448706790945 0 1 4 11 10 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 74249689956865 0 2 10 11 4 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
          · rcases e43 G with r5_7|b5_7
            · rcases e38 G with r4_8|b4_8
              · rcases e17 G with r1_9|b1_9
                · rcases e24 G with r2_8|b2_8
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 105567889216545 0 1 8 2 3 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 132393490993185 0 1 6 7 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 92605400512545 0 1 9 10 11 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 9278827309345 0 1 5 4 6 7 9 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 74330975568385 0 2 10 11 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 517094025505 0 1 5 4 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 132148711827745 0 1 9 7 6 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 92941381411585 0 3 2 10 11 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 131942556543265 0 1 5 7 6 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
    · exact Or.inr (fast10 151115827251745 0 1 5 4 6 7 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
  · rcases e41 G with r4_11|b4_11
    · rcases e46 G with r5_10|b5_10
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 78718754426880 3 7 6 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
        · rcases e20 G with r2_4|b2_4
          · rcases e39 G with r4_9|b4_9
            · rcases e29 G with r3_5|b3_5
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 92910464344320 2 3 5 10 11 7 6 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_2 G r2_4))
                · rcases e57 G with r8_11|b8_11
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 111631368003840 2 3 7 6 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 129950683533345 0 1 9 4 5 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 76446935097600 2 3 7 11 10 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                          · exact Or.inr (fast10 150995601459745 0 1 5 8 9 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                      · exact Or.inr (fast10 132230601025825 0 1 8 9 7 6 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 151075561933345 0 1 5 4 6 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
              · exact Or.inr (fast10 289214536225 0 1 8 9 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 150978421852705 0 1 5 4 9 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
          · exact Or.inr (fast10 111714366587920 1 5 4 2 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))
      · exact Or.inr (fast10 10184819149345 0 1 8 9 7 6 4 5 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_0 G b0_2))
    · exact Or.inr (fast10 150922299116065 0 1 8 9 7 6 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
end WildCycles.Offset
