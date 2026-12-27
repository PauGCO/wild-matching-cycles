import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_270 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (r6_11 : G.red 6 11) (b4_11 : G.blue 4 11) (b5_10 : G.blue 5 10) (b0_9 : G.blue 0 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e13 G with r1_5|b1_5
  · rcases e23 G with r2_7|b2_7
    · rcases e57 G with r8_11|b8_11
      · exact Or.inl (fast9 105851737082145 0 1 5 9 8 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
      · rcases e11 G with r1_3|b1_3
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 111052942739745 0 1 5 4 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
          · rcases e5 G with r0_7|b0_7
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 130088519611425 0 1 3 2 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 444937024065 0 2 3 1 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                · rcases e27 G with r2_11|b2_11
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 123508629714465 0 1 3 8 9 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                    · rcases e43 G with r5_7|b5_7
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 74218736716065 0 1 10 11 6 7 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e22 G with r2_6|b2_6
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 371791967265 0 1 3 2 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 590112371745 0 1 3 2 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150634287355425 0 1 5 7 3 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 87962918925345 0 1 3 2 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 111051868768545 0 1 5 7 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 141035572300065 0 1 5 9 8 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 4026653827105 0 1 10 5 4 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 123444208338465 0 1 5 9 8 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 4025542408225 0 1 10 7 6 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 7741836182305 0 1 2 3 4 5 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 4024523122465 0 1 10 5 4 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 4026402168865 0 1 10 5 4 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 123491454223905 0 1 4 5 9 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 151351799775265 0 1 4 5 7 6 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 74218736716065 0 1 10 11 6 7 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                      · exact Or.inr (fast10 186398732919040 2 3 4 5 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                    · exact Or.inr (fast10 144761877260065 0 1 10 5 4 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
            · rcases e30 G with r3_6|b3_6
              · rcases e26 G with r2_10|b2_10
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 298620840225 0 1 5 9 8 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 551172847905 0 1 3 6 7 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 132237851887905 0 1 5 9 8 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e18 G with r1_10|b1_10
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 298083977505 0 1 5 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 482454615585 0 1 3 6 7 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 150908091655440 1 4 5 9 2 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_1 G r1_10))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 74218736716065 0 1 10 11 6 7 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 149161334997025 0 1 4 6 7 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 129968262612240 1 5 9 8 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                              · exact Or.inr (fast10 3335734519585 0 1 10 5 4 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 7733783118625 0 1 2 3 4 5 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 132217719228705 0 1 5 9 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                      · exact Or.inr (fast10 57830129692705 0 1 11 10 5 4 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                · exact Or.inr (fast10 149160506709505 0 7 6 4 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 149160513060865 0 7 6 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
        · rcases e26 G with r2_10|b2_10
          · rcases e31 G with r3_7|b3_7
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 130019803268385 0 1 5 9 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
              · rcases e49 G with r6_9|b6_9
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 129968262612240 1 5 9 8 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                  · exact Or.inr (fast10 6621387830305 0 1 3 2 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 7179731218465 0 1 3 4 5 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 9523107868705 0 1 3 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 146960902730785 0 1 3 2 10 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
    · rcases e1 G with r0_3|b0_3
      · rcases e4 G with r0_6|b0_6
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 88468608817185 0 1 7 6 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
          · rcases e10 G with r1_2|b1_2
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 148709104288545 0 1 2 9 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
              · rcases e11 G with r1_3|b1_3
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 444685365825 0 2 3 1 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 345902625825 0 1 3 2 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 277182030705 0 3 2 9 5 4 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 148709101823265 0 1 5 9 2 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                          · exact Or.inr (fast10 6225559512865 0 1 4 5 10 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 4026536388385 0 1 10 5 4 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 9523385807905 0 1 3 2 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 149159925859105 0 1 2 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 9522789110785 0 6 7 2 3 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 9523107865345 0 3 2 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
  · rcases e52 G with r7_8|b7_8
    · rcases e27 G with r2_11|b2_11
      · rcases e31 G with r3_7|b3_7
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 95177356550400 2 3 7 6 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9))
          · rcases e24 G with r2_8|b2_8
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 507620443425 0 1 7 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 371250661665 0 1 4 5 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e35 G with r3_11|b3_11
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 95074201389345 0 1 7 3 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 88541623249185 0 1 7 6 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 76447783848225 0 1 6 11 10 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 141099221939745 0 1 7 8 9 2 3 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_0 G r0_6))
                              · exact Or.inr (fast10 9305486282785 0 1 5 4 3 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 7324328757025 0 1 4 6 7 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 53284782547200 2 3 11 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                            · exact Or.inr (fast10 93084829779745 0 1 5 10 11 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 727547414305 0 1 5 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e21 G with r2_5|b2_5
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150659785573665 0 1 7 3 2 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 74248794147105 0 1 10 11 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 434671978785 0 1 7 6 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                            · exact Or.inr (fast10 132667248239905 0 1 5 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 132667249222945 0 1 4 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e11 G with r1_3|b1_3
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 113800611117345 0 1 3 7 6 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 516476451105 0 1 3 7 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                            · exact Or.inr (fast10 93086843011105 0 1 5 10 11 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 76592292769825 0 1 3 11 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 71096607135265 0 1 4 11 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 93084829775905 0 1 5 10 11 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e14 G with r1_6|b1_6
          · rcases e11 G with r1_3|b1_3
            · rcases e24 G with r2_8|b2_8
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 76416116197665 0 1 6 11 10 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 92395316197665 0 1 3 10 11 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_2 G r2_8) (r2_0 G r0_2))
                  · exact Or.inr (fast10 9523640430625 0 1 5 4 6 7 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 727547410465 0 1 5 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 9523107868705 0 1 3 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 9523074322465 0 1 6 7 3 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 132667248236065 0 1 5 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 93087094669345 0 1 5 10 11 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_271 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (b6_11 : G.blue 6 11) (r1_5 : G.red 1 5) (r6_8 : G.red 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e37 G with r4_7|b4_7
  · exact Or.inl (fast9 581266835745 0 1 5 4 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
  · rcases e29 G with r3_5|b3_5
    · exact Or.inl (fast9 434671487265 0 1 7 6 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
    · rcases e11 G with r1_3|b1_3
      · rcases e2 G with r0_4|b0_4
        · exact Or.inl (fast9 225041777265 0 2 9 8 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
        · rcases e27 G with r2_11|b2_11
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 148730526304545 0 1 5 9 8 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e23 G with r2_7|b2_7
              · rcases e17 G with r1_9|b1_9
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 167487138627840 2 7 6 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 572110801185 0 1 7 6 8 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 71023309554960 1 5 4 11 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 74321844241680 1 5 10 11 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 148659102550305 0 1 9 8 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 151067757119265 0 1 7 6 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 92803908514320 1 2 3 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 654566491425 0 1 5 4 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 71023310406945 0 1 5 11 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_2 G r2_11) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 74321842144545 0 1 10 11 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e1 G with r0_3|b0_3
                                            · exact Or.inl (fast9 298335639585 0 1 5 9 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 108852816685345 0 1 10 7 6 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 169326809596705 0 1 2 3 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 444937024065 0 2 3 1 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 74321842144545 0 1 10 11 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 144545669251105 0 1 10 5 4 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 148436911735585 0 1 2 3 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 298335635745 0 1 5 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 132668690939905 0 4 5 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 298335639585 0 1 5 9 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                  · exact Or.inr (fast10 5722886152225 0 1 9 8 10 6 7 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
              · rcases e6 G with r0_8|b0_8
                · rcases e18 G with r1_10|b1_10
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 57829167727185 0 2 11 10 1 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_1 G r1_10) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 132668687791105 0 4 3 2 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 73668983686945 0 1 10 11 6 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 150677774025985 0 4 5 3 2 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 444937024065 0 2 3 1 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
            · rcases e17 G with r1_9|b1_9
              · rcases e18 G with r1_10|b1_10
                · rcases e6 G with r0_8|b0_8
                  · rcases e53 G with r7_9|b7_9
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 76454720189025 0 2 3 11 10 1 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 452988241185 0 1 5 4 2 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
                        · rcases e33 G with r3_9|b3_9
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 74248542488865 0 1 10 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 573213772065 0 1 5 4 8 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 6087948382785 0 2 3 1 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 74046964238625 0 1 10 11 9 7 6 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) r6_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 148462678197505 0 4 5 3 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 184272723124480 2 3 5 4 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11))
                          · exact Or.inr (fast10 148806272434945 0 4 2 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 113905220338945 0 4 5 3 2 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                  · exact Or.inr (fast10 150676635412225 0 7 6 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                · exact Or.inr (fast10 73670122300705 0 1 10 11 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 111276697683745 0 1 9 8 10 11 2 3 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_7 (b7_0 G b0_7))
      · rcases e7 G with r0_9|b0_9
        · rcases e6 G with r0_8|b0_8
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 434671978785 0 1 7 6 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e9 G with r0_11|b0_11
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 167135488180305 0 8 6 7 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e53 G with r7_9|b7_9
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 167479078843905 0 8 6 7 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 158764346376225 0 1 7 6 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 167560438874145 0 1 7 6 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e33 G with r3_9|b3_9
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 298341905025 0 2 3 9 8 6 7 1 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_0 G r0_5))
                            · exact Or.inr (fast10 150634831885345 0 1 3 2 4 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 225041777265 0 2 9 8 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 130041275625505 0 1 3 9 8 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151067757119265 0 1 7 6 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                      · exact Or.inr (fast10 11585506849825 0 1 3 2 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
              · rcases e53 G with r7_9|b7_9
                · rcases e39 G with r4_9|b4_9
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 382389745185 0 1 5 4 9 2 3 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_6 r6_8 (r8_0 G r0_8))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 572109818145 0 1 7 6 8 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                      · exact Or.inr (fast10 185853241864225 0 1 3 6 7 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 315549050145 0 1 5 9 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                    · exact Or.inr (fast10 186334019203105 0 1 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186334472123425 0 1 3 2 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 150677775265825 0 1 3 5 4 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · exact Or.inr (fast10 132668687921185 0 1 3 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_272 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (b6_11 : G.blue 6 11) (r1_5 : G.red 1 5) (b6_8 : G.blue 6 8) (r0_9 : G.red 0 9) (r3_6 : G.red 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e37 G with r4_7|b4_7
  · exact Or.inl (fast9 619921569825 0 1 5 4 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
  · rcases e38 G with r4_8|b4_8
    · exact Or.inl (fast9 363329713680 1 5 4 8 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7))
    · rcases e3 G with r0_5|b0_5
      · rcases e50 G with r6_10|b6_10
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 94558120872225 0 1 5 4 11 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 111631367407905 0 1 7 6 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 76484881446945 0 1 5 11 10 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 6116137531425 0 1 5 4 10 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
                · rcases e21 G with r2_5|b2_5
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 149052648870945 0 1 5 2 3 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 113252250965025 0 1 5 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 290318218785 0 1 8 9 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 481917752865 0 1 7 6 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 654281045025 0 1 5 2 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e53 G with r7_9|b7_9
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 57795344885025 0 1 11 10 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 298906056225 0 1 5 9 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 6049303118625 0 1 2 3 10 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 129757807793185 0 1 8 2 3 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 113527128851745 0 1 5 9 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 123434508654625 0 1 8 9 7 6 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_0 G b0_4))
                                    · exact Or.inr (fast10 123581644817185 0 1 2 3 8 9 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                · exact Or.inr (fast10 140751792666145 0 1 8 6 7 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 481917752865 0 1 7 6 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                              · rcases e58 G with r9_10|b9_10
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 9416299533345 0 1 5 2 3 7 6 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 167140062291745 0 1 8 6 7 3 2 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                · exact Or.inr (fast10 146522819425825 0 1 8 9 10 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 580702459425 0 1 7 6 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 57793172236065 0 1 11 10 6 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_5 r5_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 52813757769505 0 1 11 5 4 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e33 G with r3_9|b3_9
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 113800325912865 0 1 7 6 3 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 589827158625 0 2 3 6 7 1 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57724453807905 0 1 11 10 6 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
                            · exact Or.inr (fast10 52821813052705 0 1 11 3 2 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 167350811173120 2 3 9 8 6 7 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5))
                    · exact Or.inr (fast10 167633741881600 2 3 4 7 6 8 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5))
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 589827158625 0 2 3 6 7 1 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_5 r5_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e27 G with r2_11|b2_11
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 132560743061025 0 1 7 6 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
              · rcases e10 G with r1_2|b1_2
                · rcases e11 G with r1_3|b1_3
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 95176484140065 0 1 3 2 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 581524538145 0 1 2 3 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 123764658427425 0 1 7 6 3 2 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 580702459425 0 1 7 6 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 619893437025 0 2 3 6 7 1 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 150634252756785 0 5 1 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_1 G r1_5) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 169352573961505 0 1 4 3 2 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 132604263411745 0 1 3 4 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 132602921304865 0 1 2 3 4 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
            · rcases e18 G with r1_10|b1_10
              · rcases e29 G with r3_5|b3_5
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 74101080229665 0 1 10 11 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 74287197222945 0 1 10 11 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 619893437025 0 2 3 6 7 1 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 3849457788705 0 1 10 7 6 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
                        · exact Or.inr (fast10 113294946026785 0 1 4 3 2 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_0 G b0_8))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 619893437025 0 2 3 6 7 1 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 131984500413985 0 1 4 5 3 2 11 10 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_0 G b0_8))
              · exact Or.inr (fast10 73712527697185 0 1 10 11 2 3 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_7 (b7_6 G) b6_8 (b8_0 G b0_8))
      · rcases e18 G with r1_10|b1_10
        · rcases e27 G with r2_11|b2_11
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 123799009777185 0 1 7 6 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
            · rcases e17 G with r1_9|b1_9
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 92361529194000 1 5 4 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7))
                · rcases e33 G with r3_9|b3_9
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 74148322052385 0 1 10 11 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 74287482438945 0 1 10 11 2 7 6 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_0 G r0_9))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 589827158625 0 2 3 6 7 1 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 150677773042945 0 5 4 3 2 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 113868760171905 0 7 6 3 2 11 10 1 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 148806274596865 0 5 4 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 111276288704545 0 1 9 8 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
          · rcases e17 G with r1_9|b1_9
            · rcases e5 G with r0_7|b0_7
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 74287197222945 0 1 10 11 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
                · rcases e16 G with r1_8|b1_8
                  · rcases e33 G with r3_9|b3_9
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 414870435105 0 1 5 4 2 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_3 G r3_9) r3_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 74103620923425 0 1 10 11 8 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 95211422236785 0 7 6 3 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_1 G r1_10) r1_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e10 G with r1_2|b1_2
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 481917752865 0 1 7 6 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                              · rcases e11 G with r1_3|b1_3
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 74148322052385 0 1 10 11 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e58 G with r9_10|b9_10
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167607676196385 0 1 7 6 3 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 57520752195105 0 1 11 10 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 298906056225 0 1 5 9 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                                          · exact Or.inr (fast10 52804603954465 0 1 11 3 2 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 289496140065 0 1 8 9 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 186398732919040 2 3 4 5 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                                · exact Or.inr (fast10 87997029102625 0 1 3 2 11 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 87997029106465 0 1 2 3 11 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 3644686628385 0 1 10 5 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 186042506748160 2 3 9 8 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
                  · exact Or.inr (fast10 105567421564705 0 1 8 6 7 11 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 113286895060225 0 5 4 3 2 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 105776549562145 0 1 9 8 6 11 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
        · rcases e59 G with r9_11|b9_11
          · rcases e27 G with r2_11|b2_11
            · rcases e24 G with r2_8|b2_8
              · rcases e53 G with r7_9|b7_9
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 111703512844065 0 1 5 4 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 148710393645345 0 1 5 9 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 130361719805985 0 1 7 6 3 10 11 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_0 G r0_9))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 141245166934305 0 1 7 6 3 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 88237539363105 0 1 5 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 73698797781025 0 1 10 11 7 6 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_3 G b3_8) b3_4 (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 57202650468385 0 1 11 10 3 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 74184380710945 0 1 10 11 6 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 73693143861025 0 1 10 11 6 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
            · rcases e32 G with r3_8|b3_8
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 298620840225 0 1 5 9 8 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                · exact Or.inr (fast10 3317420361505 0 1 10 8 6 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 73697489151265 0 1 10 11 2 3 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 109214704402465 0 1 10 8 9 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))

theorem b910_273 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (b6_11 : G.blue 6 11) (r1_5 : G.red 1 5) (b6_8 : G.blue 6 8) (r0_9 : G.red 0 9) (b3_6 : G.blue 3 6) (r6_10 : G.red 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · exact Or.inl (fast9 111670022141985 0 1 7 6 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
  · rcases e3 G with r0_5|b0_5
    · rcases e57 G with r8_11|b8_11
      · exact Or.inl (fast9 111631367407905 0 1 7 6 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
      · rcases e41 G with r4_11|b4_11
        · exact Or.inl (fast9 111670030958625 0 1 7 6 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
        · rcases e21 G with r2_5|b2_5
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 6116914259745 0 1 7 6 10 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) r2_5 r5_9 (r9_0 G r0_9))
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 111532592597025 0 1 7 6 10 11 9 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) r2_5 (r5_0 G r0_5))
              · rcases e23 G with r2_7|b2_7
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 76486760466465 0 1 5 11 10 6 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 6118016550945 0 1 5 4 10 6 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e53 G with r7_9|b7_9
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 57794782824225 0 1 11 10 6 7 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) r2_5 r5_9 (r9_0 G r0_9))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 6087951516705 0 1 5 2 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 7217813390625 0 1 5 4 2 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 6152376026145 0 1 5 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 52822062495265 0 1 11 5 4 2 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 6078260577825 0 1 7 6 10 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                          · exact Or.inr (fast10 109515346551040 2 3 10 4 5 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
                      · rcases e31 G with r3_7|b3_7
                        · rcases e2 G with r0_4|b0_4
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 507888874065 0 2 3 7 1 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 10172498994465 0 1 5 9 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 99243816093985 0 1 8 9 11 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_0 G b0_10))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 580987662945 0 2 3 7 6 1 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                              · exact Or.inr (fast10 113610525939745 0 1 6 8 9 11 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_0 G b0_4))
                            · exact Or.inr (fast10 148447031875105 0 1 8 6 3 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 134729708151040 2 3 7 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 111670029453345 0 1 7 6 10 11 5 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) r2_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 109215271624960 2 3 10 8 9 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
          · rcases e53 G with r7_9|b7_9
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 7972905322785 0 1 5 9 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
              · rcases e16 G with r1_8|b1_8
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167350833775185 0 2 9 8 1 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 6049297074465 0 1 5 4 10 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 95178740216865 0 1 3 2 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 95178744594465 0 1 4 5 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 113595845194785 0 1 3 2 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 517818626625 0 2 3 1 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 132376322187520 2 3 6 7 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5))
                            · exact Or.inr (fast10 185851946689825 0 1 4 5 2 3 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e17 G with r1_9|b1_9
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 95178740216385 0 2 3 1 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 57177447880225 0 1 11 10 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 176145291634465 0 1 9 8 6 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 185851947922465 0 1 3 2 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e9 G with r0_11|b0_11
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 167471096266785 0 1 5 4 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 167333656024065 0 5 9 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 95138704072960 2 3 7 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
                      · exact Or.inr (fast10 148724668260385 0 1 8 9 4 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 185830423758625 0 1 8 6 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 148804572094720 2 3 6 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
    · rcases e23 G with r2_7|b2_7
      · rcases e17 G with r1_9|b1_9
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 94560268323105 0 1 5 4 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
          · rcases e16 G with r1_8|b1_8
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 6118016550945 0 1 5 4 10 6 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 76486760466465 0 1 5 11 10 6 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
                · rcases e11 G with r1_3|b1_3
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 149053987894305 0 1 3 2 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 130396364735265 0 1 2 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 111704381850225 0 2 7 6 10 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11) r1_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 6152372892705 0 1 3 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 59669991753505 0 1 11 9 8 10 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 53074650038305 0 1 11 9 8 7 6 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 141244389475105 0 1 2 3 6 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 94835145967905 0 1 5 9 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · exact Or.inr (fast10 132375265226785 0 1 3 6 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
            · rcases e31 G with r3_7|b3_7
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 5774418938145 0 1 5 9 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 111338582536225 0 1 8 9 10 11 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 92373886001185 0 1 8 10 11 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 111274158026785 0 1 9 8 10 11 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · rcases e17 G with r1_9|b1_9
        · rcases e9 G with r0_11|b0_11
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 167350833775185 0 2 9 8 1 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 167333658427425 0 1 9 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 92374020220705 0 1 8 10 11 3 2 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 185853555197185 0 5 4 3 2 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 225043908385 0 1 9 8 6 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))

theorem b910_274 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (_b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (b6_11 : G.blue 6 11) (r1_5 : G.red 1 5) (b6_8 : G.blue 6 8) (r0_9 : G.red 0 9) (b3_6 : G.blue 3 6) (_b6_10 : G.blue 6 10) (r5_7 : G.red 5 7) (r3_11 : G.red 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e40 G with r4_10|b4_10
  · exact Or.inl (fast9 111669153134625 0 1 5 4 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
  · rcases e54 G with r7_10|b7_10
    · exact Or.inl (fast9 111670226614305 0 1 5 7 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
    · rcases e41 G with r4_11|b4_11
      · exact Or.inl (fast9 106172401416225 0 1 7 5 4 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
      · rcases e46 G with r5_10|b5_10
        · exact Or.inl (fast9 111669959227425 0 1 7 5 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
        · rcases e59 G with r9_11|b9_11
          · rcases e6 G with r0_8|b0_8
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 141357124449825 0 1 5 7 6 2 3 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_0 G r0_9))
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 123734522357025 0 1 7 5 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 123558429034785 0 1 7 5 4 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 88550417655585 0 1 5 7 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 150931436151040 2 3 4 9 8 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5))
            · rcases e10 G with r1_2|b1_2
              · rcases e12 G with r1_4|b1_4
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 123558965774625 0 1 4 5 7 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_9 r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 76484786467425 0 2 3 11 10 1 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 3962229317665 0 1 10 5 4 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 141357124449825 0 1 5 7 6 2 3 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_0 G r0_9))
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 130086778997025 0 1 7 5 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 9459497911585 0 1 4 3 2 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 7741836182305 0 1 2 3 4 5 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_0 G b0_8))
          · rcases e24 G with r2_8|b2_8
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 158699851122465 0 1 7 5 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
              · rcases e10 G with r1_2|b1_2
                · rcases e12 G with r1_4|b1_4
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 76484786467425 0 2 3 11 10 1 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 508152748065 0 1 4 5 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 654718612065 0 2 3 5 4 1 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 74036773691425 0 1 10 11 9 8 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                      · exact Or.inr (fast10 179875214589985 0 1 10 5 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 182073986056225 0 1 4 5 10 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 183620746953505 0 1 2 3 4 5 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 146898203910400 2 3 4 5 10 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))

theorem b910_275 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (_b6_11 : G.blue 6 11) (r1_5 : G.red 1 5) (b6_8 : G.blue 6 8) (r0_9 : G.red 0 9) (b3_6 : G.blue 3 6) (b6_10 : G.blue 6 10) (r5_7 : G.red 5 7) (b3_11 : G.blue 3 11) (r0_4 : G.red 0 4) (r3_10 : G.red 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e55 G with r7_11|b7_11
  · exact Or.inl (fast9 95177552197665 0 1 5 7 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
  · rcases e57 G with r8_11|b8_11
    · exact Or.inl (fast9 113546053585185 0 1 5 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
    · rcases e17 G with r1_9|b1_9
      · rcases e41 G with r4_11|b4_11
        · exact Or.inl (fast9 95176478717985 0 1 5 4 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 57655649981985 0 1 11 10 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
          · rcases e53 G with r7_9|b7_9
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 95177284810785 0 1 7 5 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
              · rcases e23 G with r2_7|b2_7
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167470441723425 0 1 5 7 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 149053621953825 0 1 5 7 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 507620447265 0 1 7 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 7078920410145 0 1 7 2 3 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 435679736865 0 1 3 2 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 371668944705 0 4 5 1 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 113838281469985 0 1 3 4 5 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                          · exact Or.inr (fast10 97420180660480 2 3 4 5 11 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                · rcases e49 G with r6_9|b6_9
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 8110059063585 0 1 5 7 6 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 97266669134080 2 3 4 5 11 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                  · exact Or.inr (fast10 95140660322560 2 3 4 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
            · rcases e24 G with r2_8|b2_8
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 362665288545 0 3 2 8 9 1 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                · exact Or.inr (fast10 57610410237985 0 1 11 10 8 9 7 6 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_0 G b0_3))
              · rcases e3 G with r0_5|b0_5
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 95177284810785 0 1 7 5 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 95221694275840 2 3 4 5 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
                · exact Or.inr (fast10 52803496675105 0 1 11 7 6 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
      · rcases e3 G with r0_5|b0_5
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 95177284810785 0 1 7 5 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
          · rcases e4 G with r0_6|b0_6
            · rcases e10 G with r1_2|b1_2
              · rcases e1 G with r0_3|b0_3
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 111669158560545 0 1 2 3 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 298658956065 0 1 2 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167470174336545 0 1 7 5 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 363082031985 0 3 2 8 9 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 176147749365025 0 1 9 8 2 3 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 123370344128545 0 1 9 8 6 7 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
              · exact Or.inr (fast10 106280984523280 1 2 3 4 5 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
            · exact Or.inr (fast10 111274188378145 0 1 9 8 10 11 5 4 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 123370346217505 0 1 9 8 6 7 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_3 G b3_11) b3_4 (b4_5 G) (b5_0 G b0_5))

theorem b910_276 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (b6_11 : G.blue 6 11) (r1_5 : G.red 1 5) (b6_8 : G.blue 6 8) (r0_9 : G.red 0 9) (b3_6 : G.blue 3 6) (b6_10 : G.blue 6 10) (r5_7 : G.red 5 7) (b3_11 : G.blue 3 11) (r0_4 : G.red 0 4) (b3_10 : G.blue 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · rcases e22 G with r2_6|b2_6
    · exact Or.inl (fast9 289751500065 0 1 8 9 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
    · rcases e31 G with r3_7|b3_7
      · exact Or.inl (fast9 289650861345 0 1 8 9 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
      · rcases e47 G with r5_11|b5_11
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 130030143866145 0 1 8 9 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 76520751235185 0 4 5 11 10 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e59 G with r9_11|b9_11
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 88404121389345 0 1 7 5 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 129965719355985 0 2 9 8 1 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_1 G r1_8) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 70740413120625 0 4 5 11 9 8 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 94845770172705 0 1 8 9 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 111566880571425 0 1 7 5 10 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                            · rcases e17 G with r1_9|b1_9
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 113594176438305 0 1 7 6 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                · exact Or.inr (fast10 3951544456225 0 1 10 2 3 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                              · exact Or.inr (fast10 9022015366945 0 1 9 8 4 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                        · rcases e17 G with r1_9|b1_9
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 298240782945 0 2 3 9 8 1 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e52 G with r7_8|b7_8
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 141245641066785 0 1 4 5 7 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 88542365813025 0 1 4 5 11 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 144038611478305 0 1 10 5 4 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 3816519196705 0 1 10 5 4 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 6086140851745 0 1 4 5 10 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                          · exact Or.inr (fast10 7920096466465 0 1 9 8 3 2 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                    · rcases e17 G with r1_9|b1_9
                      · rcases e49 G with r6_9|b6_9
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 564374276385 0 1 8 4 5 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
                          · exact Or.inr (fast10 3334633772065 0 1 10 2 3 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 3805486339105 0 1 10 2 3 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 7920065009185 0 1 9 8 3 2 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · rcases e44 G with r5_8|b5_8
                · rcases e11 G with r1_3|b1_3
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 363196479105 0 4 5 8 9 2 3 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_1 G r1_3) r1_7 (r7_0 G r0_7))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 111703516787265 0 2 3 1 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 109369882596385 0 1 10 2 3 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 225075331665 0 2 9 8 1 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e20 G with r2_4|b2_4
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150920863548705 0 1 8 9 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 169904717443105 0 1 3 4 5 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 92802307989760 2 3 7 10 11 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                        · exact Or.inr (fast10 149097189225505 0 1 3 2 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 92801503670305 0 1 3 10 11 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 134576764821760 2 3 4 5 8 9 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_2 G b2_10))
        · rcases e23 G with r2_7|b2_7
          · rcases e53 G with r7_9|b7_9
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 507620447265 0 1 7 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 435679736385 0 2 3 1 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 436093454145 0 4 5 1 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 370248581745 0 2 7 6 9 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) (r4_0 G r0_4))
                      · exact Or.inr (fast10 113902705979425 0 1 3 4 5 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                    · exact Or.inr (fast10 150856606830625 0 1 9 8 3 4 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
            · exact Or.inr (fast10 95140408664320 2 3 4 5 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6))
          · rcases e53 G with r7_9|b7_9
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 298240782945 0 2 3 9 8 1 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 111276855927040 2 3 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (fast10 95213641212160 2 3 4 5 11 10 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7))
  · rcases e3 G with r0_5|b0_5
    · rcases e47 G with r5_11|b5_11
      · rcases e26 G with r2_10|b2_10
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 76519140521505 0 1 5 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 148778548987425 0 1 7 6 9 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
            · rcases e9 G with r0_11|b0_11
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 167560636008225 0 1 5 7 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 129743186380065 0 1 7 3 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 129743253472545 0 1 7 6 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 167538894112545 0 1 7 5 4 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 92361281512305 0 3 2 10 11 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 113868982781985 0 1 7 5 4 11 10 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 113537595058465 0 1 8 9 4 11 10 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 167538961942305 0 1 7 6 5 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 76348152940065 0 1 7 11 10 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 148724416602145 0 1 8 9 4 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 290353153825 0 1 8 9 4 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 130018064270625 0 1 7 9 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · exact Or.inr (fast10 186106671235105 0 1 8 9 7 6 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e44 G with r5_8|b5_8
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 92939608918305 0 1 7 10 11 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e1 G with r0_3|b0_3
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 443263026465 0 1 7 6 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                · rcases e39 G with r4_9|b4_9
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 276581393265 0 3 2 9 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 70850591496225 0 1 7 11 5 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 508152748065 0 1 4 5 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 298775421825 0 3 2 9 8 5 4 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4) r1_7 (r7_0 G r0_7))
                              · exact Or.inr (fast10 167416298501665 0 1 8 9 6 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                          · exact Or.inr (fast10 111714112779280 1 4 3 2 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 481914427425 0 1 7 6 5 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 11282969757985 0 1 8 9 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_0 G b0_10))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 298657522545 0 3 2 9 8 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 9086439876385 0 1 8 9 4 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · rcases e59 G with r9_11|b9_11
                · rcases e46 G with r5_10|b5_10
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 443263026465 0 1 7 6 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 92773175822625 0 1 5 10 11 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 92801361545505 0 1 5 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 130293005551905 0 1 7 6 5 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 148731234680865 0 1 7 9 8 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                · exact Or.inr (fast10 131954353023265 0 1 8 6 5 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 9085835913505 0 1 8 9 4 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 167414973114145 0 1 8 9 7 6 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 370247469345 0 1 7 6 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                      · exact Or.inr (fast10 6611371862305 0 1 8 6 7 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 9083947493665 0 1 8 9 6 4 5 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 97046765807905 0 1 8 9 11 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
          · rcases e5 G with r0_7|b0_7
            · rcases e1 G with r0_3|b0_3
              · rcases e4 G with r0_6|b0_6
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 92840824707105 0 1 7 10 11 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 111531714189345 0 1 5 4 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 436097532705 0 1 2 3 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 111052980233025 0 3 2 1 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 298658956065 0 1 2 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 151076553622305 0 1 2 7 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_5 G r5_7) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 150995488211745 0 1 2 8 9 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 150978308358945 0 1 2 3 9 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e37 G with r4_7|b4_7
                                            · exact Or.inl (fast9 151115209704225 0 1 2 7 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_4 G r4_7) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                            · exact Or.inr (fast10 169550147887360 2 3 9 8 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10))
                                    · exact Or.inr (fast10 169760600039680 2 3 4 5 8 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10))
                                  · rcases e31 G with r3_7|b3_7
                                    · exact Or.inl (fast9 70714643215905 0 1 5 11 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 169339693391905 0 1 8 5 4 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 169335397307920 1 8 5 4 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                        · exact Or.inr (fast10 75910990017040 1 2 3 11 10 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_1 G b1_8))
                    · exact Or.inr (fast10 134576764821760 2 3 4 5 8 9 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_2 G b2_10))
                · exact Or.inr (fast10 167138824644385 0 1 8 5 4 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
              · exact Or.inr (fast10 131954385463585 0 1 8 5 4 6 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 8811817821985 0 1 8 5 4 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
      · rcases e1 G with r0_3|b0_3
        · rcases e4 G with r0_6|b0_6
          · rcases e10 G with r1_2|b1_2
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 298658956065 0 1 2 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 436097532705 0 1 2 3 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e5 G with r0_7|b0_7
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 444685361985 0 3 2 1 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 151075479888705 0 3 2 1 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 150909319840545 0 1 2 9 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 363082031985 0 3 2 8 9 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 483341443905 0 3 2 1 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 590112367425 0 3 2 1 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 75903249049360 1 4 5 11 10 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                                  · exact Or.inr (fast10 94603504218145 0 1 4 5 11 10 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 92361282945825 0 1 2 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 277179688305 0 4 5 9 2 3 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 95221694275600 1 3 4 5 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))
                            · exact Or.inr (fast10 99546441130240 2 3 4 5 11 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_2 G b2_10))
                      · exact Or.inr (fast10 169338842079265 0 1 8 7 6 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 131957122220065 0 1 8 3 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 297972343665 0 3 2 9 8 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 113295202988560 1 2 3 4 5 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_1 G b1_8))
          · rcases e24 G with r2_8|b2_8
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 443191498785 0 1 7 5 4 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
              · exact Or.inr (fast10 132229332570145 0 1 8 9 4 5 11 10 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_0 G b0_6))
            · exact Or.inr (fast10 150646153434145 0 1 8 2 3 4 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
        · rcases e49 G with r6_9|b6_9
          · rcases e20 G with r2_4|b2_4
            · rcases e52 G with r7_8|b7_8
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 443542440225 0 1 5 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 620495189025 0 1 3 2 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 148847547386145 0 1 5 7 6 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 620491990305 0 1 5 4 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                        · exact Or.inr (fast10 92374418563105 0 1 8 10 11 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                    · exact Or.inr (fast10 111338596114465 0 1 8 9 10 11 5 4 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_0 G b0_3))
              · exact Or.inr (fast10 150647143309345 0 1 8 7 6 4 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
            · exact Or.inr (fast10 111063634323745 0 1 8 6 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 150920947474465 0 1 8 9 6 4 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
    · rcases e22 G with r2_6|b2_6
      · rcases e33 G with r3_9|b3_9
        · exact Or.inl (fast9 481917756705 0 1 7 6 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
        · exact Or.inr (fast10 130030280200225 0 1 8 9 3 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 92372006954785 0 1 8 10 11 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_277 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (b6_11 : G.blue 6 11) (r1_5 : G.red 1 5) (b6_8 : G.blue 6 8) (r0_9 : G.red 0 9) (b3_6 : G.blue 3 6) (b6_10 : G.blue 6 10) (r5_7 : G.red 5 7) (b3_11 : G.blue 3 11) (b0_4 : G.blue 0 4) (_r1_9 : G.red 1 9) (r1_11 : G.red 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · rcases e41 G with r4_11|b4_11
    · exact Or.inl (fast9 95176478717985 0 1 5 4 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
    · rcases e53 G with r7_9|b7_9
      · rcases e40 G with r4_10|b4_10
        · exact Or.inl (fast9 7216354916385 0 1 7 5 4 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 95177284810785 0 1 7 5 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
          · rcases e23 G with r2_7|b2_7
            · exact Or.inl (fast9 57794967393825 0 1 11 10 3 2 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 92979465302625 0 2 3 10 11 1 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11) r1_7 (r7_6 G) r6_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 95140660322560 2 3 4 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 93011819115105 0 2 3 10 11 1 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11) r1_5 r5_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 57794967393825 0 1 11 10 3 2 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
          · exact Or.inr (fast10 93014554190080 2 3 6 10 11 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7))
  · rcases e23 G with r2_7|b2_7
    · rcases e40 G with r4_10|b4_10
      · exact Or.inl (fast9 57794965604385 0 1 11 10 4 5 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
      · rcases e38 G with r4_8|b4_8
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 74320120840785 0 2 10 11 1 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_1 G r1_11) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 654183969825 0 1 3 2 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 53075066095905 0 1 11 9 8 4 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_0 G r0_2))
              · exact Or.inr (fast10 111566222144545 0 1 3 2 10 11 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_0 G b0_4))
        · rcases e10 G with r1_2|b1_2
          · rcases e41 G with r4_11|b4_11
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 111670232285985 0 1 2 7 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
              · rcases e16 G with r1_8|b1_8
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 111669963850785 0 1 7 2 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150634441946145 0 1 3 2 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 132560950002465 0 1 2 7 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 123799216718625 0 1 2 7 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 74287640021025 0 1 10 11 4 5 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 53396649576225 0 1 11 4 5 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 53357994838305 0 1 11 4 5 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 3743215670305 0 1 10 2 3 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 141357312586785 0 1 3 2 7 5 4 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_9 G r9_11) (r9_0 G r0_9))
                            · exact Or.inr (fast10 130330833601825 0 1 6 3 2 10 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 53328047507745 0 1 11 4 5 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
                      · exact Or.inr (fast10 6087697380385 0 1 3 2 10 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 53396649576225 0 1 11 4 5 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 113539759624225 0 1 8 9 3 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
            · rcases e14 G with r1_6|b1_6
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 443510982945 0 1 6 7 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e11 G with r1_3|b1_3
                  · rcases e57 G with r8_11|b8_11
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 130396286092065 0 1 2 7 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_5 G r5_7) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 130396549297185 0 1 3 2 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 130396283995425 0 1 5 7 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 74103225583905 0 1 10 11 8 9 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_2 G r2_7) (r2_0 G r0_2))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 53139490605345 0 1 11 8 9 4 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_0 G r0_2))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 123799485821985 0 1 3 2 7 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 134430738161920 2 3 8 9 4 5 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_2 G b2_10))
                              · exact Or.inr (fast10 3888925791265 0 1 10 2 3 6 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e5 G with r0_7|b0_7
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 654282261105 0 2 4 5 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 57794964621345 0 1 11 10 5 4 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 57658062538785 0 1 11 10 5 4 9 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_2 G r2_9) r2_7 (r7_0 G r0_7))
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 113869523530785 0 1 3 2 7 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_0 G r0_9))
                                  · rcases e21 G with r2_5|b2_5
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 149053893522465 0 1 3 2 7 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 57795064891425 0 1 11 10 5 6 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 109214451769600 2 3 10 8 9 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                                    · exact Or.inr (fast10 95138955731200 2 3 6 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 620178649665 0 2 3 1 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 111534135063585 0 1 3 2 10 11 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) r5_7 (r7_0 G r0_7))
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 74013300782625 0 1 10 11 9 2 3 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_5 r5_7 (r7_0 G r0_7))
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 111534260892225 0 2 3 1 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                          · exact Or.inr (fast10 169841633009920 2 3 5 4 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10))
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 590112371265 0 2 3 1 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 73712527693345 0 1 10 11 3 2 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e21 G with r2_5|b2_5
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 95178362729505 0 1 3 2 11 10 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 184272407568640 2 3 6 7 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11))
                                      · exact Or.inr (fast10 151141067464960 2 3 4 7 6 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5))
                                    · exact Or.inr (fast10 97046775865600 2 3 8 9 11 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                              · exact Or.inr (fast10 132311896695040 2 3 6 7 9 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e12 G with r1_4|b1_4
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 436097528865 0 1 3 2 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 654531823425 0 5 4 1 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 167495977666320 1 6 7 5 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_1 G r1_11))
                                  · exact Or.inr (fast10 129779569476865 0 5 4 3 2 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 167495977666320 1 6 7 5 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_1 G r1_11))
                              · exact Or.inr (fast10 129779567379745 0 1 4 3 2 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e3 G with r0_5|b0_5
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 620495188545 0 2 3 1 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 74249935148545 0 4 10 11 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 148462677214465 0 5 4 3 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 148462675117345 0 1 4 3 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 619071362625 0 7 6 1 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 619605034785 0 1 6 7 5 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 148724668321825 0 1 8 9 3 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 148449796636705 0 1 8 3 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e54 G with r7_10|b7_10
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 95178488558145 0 2 3 1 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 130030219462945 0 1 8 9 6 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
                            · exact Or.inr (fast10 129756666956065 0 1 8 6 7 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
                          · exact Or.inr (fast10 148449790412065 0 1 8 3 2 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e58 G with r9_10|b9_10
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 57519820507425 0 1 11 10 9 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 57520357247265 0 1 11 10 9 4 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e55 G with r7_11|b7_11
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 132561486496545 0 1 2 3 5 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 113839517467185 0 2 1 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 113800799062305 0 1 5 4 7 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 150677771072545 0 1 3 2 4 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                              · exact Or.inr (fast10 113903942643745 0 1 3 6 7 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                            · exact Or.inr (fast10 148462675244065 0 1 3 2 4 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 580951279905 0 1 6 7 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                          · exact Or.inr (fast10 95073473277985 0 1 3 6 11 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 130105700134945 0 1 3 8 9 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                    · exact Or.inr (fast10 167569559007265 0 1 3 6 7 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
              · rcases e58 G with r9_10|b9_10
                · rcases e24 G with r2_8|b2_8
                  · rcases e33 G with r3_9|b3_9
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 57520500533025 0 1 11 10 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 57794428438305 0 1 11 10 7 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 57520358975265 0 1 11 10 9 3 2 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_0 G r0_5))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 167607344063760 1 7 5 4 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_1 G r1_11))
                              · exact Or.inr (fast10 111051809585185 0 1 6 7 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 111067914729505 0 1 6 8 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 57546128754465 0 1 11 10 9 8 2 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_7 (r7_5 G r5_7) (r5_0 G r0_5))
                      · exact Or.inr (fast10 148803498360865 0 1 6 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 76280887249185 0 1 5 11 10 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                      · exact Or.inr (fast10 167422171182625 0 1 6 9 8 2 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                    · exact Or.inr (fast10 148459899995425 0 1 6 3 2 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                · rcases e21 G with r2_5|b2_5
                  · rcases e24 G with r2_8|b2_8
                    · rcases e22 G with r2_6|b2_6
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 57828788143905 0 1 11 10 7 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e29 G with r3_5|b3_5
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 653714810145 0 1 7 6 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 95073456504865 0 1 6 3 11 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 130103209787425 0 1 6 8 9 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 113838159189025 0 1 6 2 3 11 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                    · exact Or.inr (fast10 167632624567585 0 1 6 3 2 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                  · exact Or.inr (fast10 6957907474465 0 1 6 8 9 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
          · rcases e54 G with r7_10|b7_10
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 57755773700385 0 1 11 10 7 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
              · exact Or.inr (fast10 113284151395105 0 1 2 3 6 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 94598668632865 0 1 2 3 11 10 7 6 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_4 G b4_8) (b4_0 G b0_4))
    · rcases e46 G with r5_10|b5_10
      · rcases e16 G with r1_8|b1_8
        · rcases e39 G with r4_9|b4_9
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 289782696225 0 1 8 9 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 289648511265 0 1 8 9 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 95176483156545 0 2 3 1 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 57754430867745 0 1 11 10 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · exact Or.inr (fast10 131981493548065 0 1 3 2 7 6 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_0 G b0_4))
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 111703513641585 0 2 3 5 10 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_1 G r1_11) r1_8 (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 148806275703040 2 3 5 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
        · exact Or.inr (fast10 92374160795425 0 1 8 10 11 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
      · rcases e16 G with r1_8|b1_8
        · rcases e59 G with r9_11|b9_11
          · rcases e11 G with r1_3|b1_3
            · rcases e39 G with r4_9|b4_9
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 589759459905 0 2 3 1 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                · exact Or.inr (fast10 92404228187905 0 4 5 10 11 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_0 G b0_8))
              · exact Or.inr (fast10 57692841713920 2 3 11 10 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (fast10 8827610739745 0 1 3 2 7 6 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 146744692384000 2 3 4 5 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
        · exact Or.inr (fast10 8810397333025 0 1 8 6 7 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))

theorem b910_278 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (_b6_11 : G.blue 6 11) (r1_5 : G.red 1 5) (b6_8 : G.blue 6 8) (r0_9 : G.red 0 9) (b3_6 : G.blue 3 6) (b6_10 : G.blue 6 10) (r5_7 : G.red 5 7) (b3_11 : G.blue 3 11) (b0_4 : G.blue 0 4) (r1_9 : G.red 1 9) (b1_11 : G.blue 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e31 G with r3_7|b3_7
  · rcases e24 G with r2_8|b2_8
    · rcases e38 G with r4_8|b4_8
      · exact Or.inl (fast9 645059265825 0 1 7 3 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
      · rcases e58 G with r9_10|b9_10
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 95073399474465 0 1 5 4 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
          · rcases e3 G with r0_5|b0_5
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 8109713540385 0 1 7 3 2 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 r9_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 148847201371425 0 1 7 3 2 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                · rcases e16 G with r1_8|b1_8
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 654247487265 0 1 5 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 507621426465 0 1 7 3 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 5787477898785 0 1 8 9 10 2 3 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_0 G r0_5))
                        · exact Or.inr (fast10 57827557795105 0 1 11 10 2 3 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 132560947533345 0 1 5 7 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 298620851745 0 1 5 9 8 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 654180640545 0 1 5 4 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 148448397797665 0 1 8 4 7 6 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 507621426465 0 1 7 3 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 298654397985 0 1 5 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 123433239546145 0 1 8 9 4 5 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 158618880739105 0 1 8 9 7 6 2 3 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_0 G b0_4))
            · rcases e22 G with r2_6|b2_6
              · rcases e33 G with r3_9|b3_9
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 7078915967265 0 1 7 5 4 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 95039845861665 0 1 7 5 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 654180640545 0 1 5 4 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 345614084385 0 1 5 4 9 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                          · rcases e10 G with r1_2|b1_2
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 580981397025 0 1 5 7 6 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                              · exact Or.inr (fast10 57610695319585 0 1 11 10 8 9 4 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                            · exact Or.inr (fast10 167127506305825 0 1 2 3 4 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 132560947533345 0 1 5 7 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                        · exact Or.inr (fast10 131954358441505 0 1 8 6 3 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 57690095706145 0 1 11 10 6 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 57196191254305 0 1 11 10 8 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
        · rcases e20 G with r2_4|b2_4
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 298654397985 0 1 5 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 654717510945 0 1 5 4 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 57545985789985 0 1 11 10 9 8 7 6 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_0 G b0_4))
          · exact Or.inr (fast10 57544089962785 0 1 11 10 9 8 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_0 G b0_4))
    · rcases e42 G with r5_6|b5_6
      · rcases e58 G with r9_10|b9_10
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 208143681825 0 1 9 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 57827524241185 0 1 11 10 6 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
        · exact Or.inr (fast10 57544123516705 0 1 11 10 9 8 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_0 G b0_4))
      · exact Or.inr (fast10 57196223821345 0 1 11 10 8 2 3 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
  · rcases e21 G with r2_5|b2_5
    · rcases e49 G with r6_9|b6_9
      · rcases e24 G with r2_8|b2_8
        · rcases e58 G with r9_10|b9_10
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 95073399474465 0 1 5 4 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
            · rcases e29 G with r3_5|b3_5
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 95074472954145 0 1 5 7 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 370246977825 0 1 7 6 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 516843125025 0 1 3 5 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                    · exact Or.inr (fast10 113285476790305 0 1 3 6 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 57198069317665 0 1 11 10 8 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 57546237448225 0 1 11 10 9 8 6 7 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_4 (b4_0 G b0_4))
        · exact Or.inr (fast10 57198378645025 0 1 11 10 8 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
      · exact Or.inr (fast10 57610661957665 0 1 11 10 8 9 6 7 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_4 (b4_0 G b0_4))
    · exact Or.inr (fast10 57176309266465 0 1 11 10 6 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))

theorem b910_279 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (b6_11 : G.blue 6 11) (r1_5 : G.red 1 5) (b6_8 : G.blue 6 8) (r0_9 : G.red 0 9) (b3_6 : G.blue 3 6) (b6_10 : G.blue 6 10) (b5_7 : G.blue 5 7) (r2_11 : G.red 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e1 G with r0_3|b0_3
  · rcases e40 G with r4_10|b4_10
    · rcases e17 G with r1_9|b1_9
      · exact Or.inl (fast9 129948535068705 0 1 9 5 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
      · rcases e5 G with r0_7|b0_7
        · exact Or.inl (fast9 75868725977985 0 3 2 11 10 4 5 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5) r1_7 (r7_0 G r0_7))
        · exact Or.inr (fast10 111276824461345 0 1 9 8 10 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
    · rcases e24 G with r2_8|b2_8
      · rcases e41 G with r4_11|b4_11
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 95176478717985 0 1 5 4 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 92909545589025 0 1 7 10 11 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e17 G with r1_9|b1_9
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 123146180401185 0 1 7 6 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 70957161325425 0 3 2 11 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 88540754253345 0 1 5 4 11 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 74148322056225 0 1 10 11 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 3961693437985 0 1 10 4 5 7 6 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 9940825883425 0 1 2 3 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_0 G b0_8))
              · rcases e2 G with r0_4|b0_4
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 363082031985 0 3 2 8 9 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
                  · exact Or.inr (fast10 5723489001505 0 1 9 8 10 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 113475277422625 0 1 9 8 6 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
        · rcases e53 G with r7_9|b7_9
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 443794102305 0 1 5 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 130018595346465 0 1 5 9 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 362396853105 0 3 2 8 9 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
                · rcases e10 G with r1_2|b1_2
                  · rcases e17 G with r1_9|b1_9
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 443727255585 0 1 5 4 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 130018060572705 0 1 7 9 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 642218460705 0 1 5 4 8 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 132355121517345 0 1 2 6 7 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 74012604536865 0 1 10 11 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e33 G with r3_9|b3_9
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 589827154785 0 3 2 6 7 1 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7) r1_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 345328883745 0 1 5 4 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 3961662226465 0 1 10 3 6 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 3670177103905 0 1 10 3 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                              · rcases e18 G with r1_10|b1_10
                                · rcases e20 G with r2_4|b2_4
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 590393640225 0 1 5 4 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 344728246305 0 1 6 7 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 149095551680545 0 1 6 3 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 130331912577280 2 3 6 7 5 10 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4))
                                · exact Or.inr (fast10 109214703419425 0 1 10 8 9 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 76454720185185 0 3 2 11 10 1 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10) r1_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e11 G with r1_3|b1_3
                                · rcases e33 G with r3_9|b3_9
                                  · rcases e35 G with r3_11|b3_11
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 141171283498785 0 1 5 4 8 9 2 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 70877848810785 0 1 3 11 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 141106859972385 0 1 4 5 9 8 2 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 141107727996705 0 1 7 6 9 8 2 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 130405277827105 0 1 4 5 7 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 150677203613185 0 4 5 7 6 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 5060917626625 0 4 5 10 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 150676133327905 0 1 3 2 6 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                            · rcases e33 G with r3_9|b3_9
                              · rcases e59 G with r9_11|b9_11
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 132284996163105 0 1 5 4 9 2 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 482489148225 0 3 2 1 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 73669840037665 0 1 10 11 4 3 2 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 123489778440225 0 1 7 6 9 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 73669013051425 0 1 10 11 5 7 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_0 G b0_4))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 132237751260705 0 1 5 9 8 2 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 123514672945185 0 1 5 4 9 8 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e6 G with r0_8|b0_8
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 148747605530145 0 1 5 9 3 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                            · rcases e16 G with r1_8|b1_8
                                              · rcases e11 G with r1_3|b1_3
                                                · rcases e47 G with r5_11|b5_11
                                                  · rcases e38 G with r4_8|b4_8
                                                    · exact Or.inl (fast9 105935376237345 0 1 2 3 9 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_0 G r0_8))
                                                    · rcases e55 G with r7_11|b7_11
                                                      · exact Or.inl (fast9 70812471171105 0 1 5 11 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                                      · exact Or.inr (fast10 113904047038720 2 3 4 5 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
                                                  · exact Or.inr (fast10 73669013051425 0 1 10 11 5 7 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_0 G b0_4))
                                                · exact Or.inr (fast10 167127469929505 0 1 3 2 6 7 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 9083949839905 0 1 8 9 6 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 3960068392225 0 1 10 3 2 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 74101188892705 0 1 10 11 8 9 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_0 G b0_4))
                                · exact Or.inr (fast10 109214703419425 0 1 10 8 9 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 3659456472865 0 1 10 8 9 3 2 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 113475277422625 0 1 9 8 6 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 113251939140385 0 1 2 3 6 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
          · rcases e22 G with r2_6|b2_6
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 589827154785 0 3 2 6 7 1 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7) r1_5 r5_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e18 G with r1_10|b1_10
                · rcases e10 G with r1_2|b1_2
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 507687535905 0 1 7 6 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e26 G with r2_10|b2_10
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 654281279265 0 1 5 4 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 645126358305 0 1 7 6 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 148730425677345 0 1 5 9 8 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 619893433185 0 3 2 6 7 1 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 95221690089505 0 1 4 3 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 111714364437505 0 4 3 2 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 57838294884385 0 1 11 10 4 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 9940574225185 0 1 2 3 4 5 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_0 G b0_8))
                · exact Or.inr (fast10 74330969301025 0 1 10 11 4 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 167569663402240 2 3 4 5 7 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6))
      · rcases e58 G with r9_10|b9_10
        · rcases e19 G with r1_11|b1_11
          · rcases e53 G with r7_9|b7_9
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 148847799044385 0 1 5 6 7 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 148847732197665 0 1 5 4 7 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 111325561299825 0 3 2 9 10 11 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_1 G r1_11) r1_5 (r5_4 G) (r4_0 G r0_4))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e11 G with r1_3|b1_3
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 95039039772705 0 1 5 4 11 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 95041334817825 0 1 3 2 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 76454720185185 0 3 2 11 10 1 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10) r1_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 3318307317025 0 1 10 8 2 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                            · rcases e10 G with r1_2|b1_2
                              · rcases e18 G with r1_10|b1_10
                                · rcases e9 G with r0_11|b0_11
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 148867864856865 0 1 5 4 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 130085973891105 0 1 4 5 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e34 G with r3_10|b3_10
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 167608498271265 0 1 3 2 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e55 G with r7_11|b7_11
                                            · exact Or.inl (fast9 113525920925985 0 1 5 9 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 150678022604065 0 1 4 3 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 113292735645985 0 1 4 5 6 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_0 G b0_8))
                                  · exact Or.inr (fast10 185852985763585 0 4 5 7 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 3343218149665 0 1 10 4 5 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 150676166755105 0 1 2 3 4 5 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                      · exact Or.inr (fast10 6620819633185 0 1 3 2 8 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 225613341985 0 1 9 8 2 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 76529932837120 2 3 6 11 10 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_2 G b2_8))
          · rcases e4 G with r0_6|b0_6
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 57546270311025 0 2 11 10 9 8 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (fast10 185828074930960 1 8 2 3 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 130085972908065 0 1 5 4 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
              · exact Or.inr (fast10 57617154414625 0 1 11 10 4 9 8 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 132604267536640 2 3 4 5 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
  · rcases e16 G with r1_8|b1_8
    · rcases e40 G with r4_10|b4_10
      · exact Or.inl (fast9 148721838197025 0 1 8 9 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
      · rcases e17 G with r1_9|b1_9
        · rcases e18 G with r1_10|b1_10
          · rcases e24 G with r2_8|b2_8
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 74182681757985 0 1 10 11 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
              · rcases e33 G with r3_9|b3_9
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 74148324402465 0 1 10 11 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 150977231677200 1 7 4 5 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 74311533004065 0 1 10 11 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e23 G with r2_7|b2_7
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 74287767639585 0 1 10 11 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 74257417635105 0 1 10 11 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e10 G with r1_2|b1_2
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 150909668689680 1 4 5 9 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_1 G r1_10))
                                  · exact Or.inr (fast10 150677489938465 0 1 4 5 7 6 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                · exact Or.inr (fast10 9940574225185 0 1 2 3 4 5 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_0 G b0_8))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e19 G with r1_11|b1_11
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 148778545842465 0 1 7 6 9 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 57763021914705 0 2 11 10 1 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 113293813949185 0 3 2 7 6 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 57202639743265 0 1 11 10 4 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 113903690982145 0 3 2 7 6 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e23 G with r2_7|b2_7
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 158742868949025 0 1 7 6 5 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 158764304988225 0 6 7 1 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                                · rcases e35 G with r3_11|b3_11
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 158836483982625 0 1 5 4 2 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 93011814934305 0 1 5 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 158837604648225 0 1 6 7 2 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 129743501961505 0 1 6 7 5 10 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 57610671366145 0 3 11 10 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 167569307345665 0 3 2 7 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                          · exact Or.inr (fast10 186334308409345 0 3 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 74174094181665 0 1 10 11 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · exact Or.inr (fast10 111276287729665 0 3 9 8 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 57681419764305 0 2 11 10 1 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_1 G r1_10) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 111070129300225 0 3 2 8 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
          · rcases e20 G with r2_4|b2_4
            · rcases e33 G with r3_9|b3_9
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 619353376545 0 1 7 6 5 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                · rcases e49 G with r6_9|b6_9
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 148710645303585 0 1 5 9 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e24 G with r2_8|b2_8
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 148778545842465 0 1 7 6 9 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150977562830625 0 1 7 6 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 113868176393505 0 1 5 4 2 11 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_0 G r0_9))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 383131256865 0 1 7 6 9 5 4 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_8 (r8_0 G r0_8))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 95041588757520 1 5 4 2 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                                  · exact Or.inr (fast10 3596876357665 0 1 10 9 8 6 7 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                        · exact Or.inr (fast10 3334628223265 0 1 10 4 5 7 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 57198068211745 0 1 11 10 8 6 7 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                  · exact Or.inr (fast10 3661300867105 0 1 10 8 9 6 7 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
              · exact Or.inr (fast10 3953103511585 0 1 10 4 5 7 6 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
            · exact Or.inr (fast10 3317417158945 0 1 10 8 6 7 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 5723202691105 0 1 9 8 10 4 5 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
    · exact Or.inr (fast10 92373850365985 0 1 8 10 11 6 7 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))

theorem b910_280 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (b6_11 : G.blue 6 11) (r1_5 : G.red 1 5) (b6_8 : G.blue 6 8) (r0_9 : G.red 0 9) (b3_6 : G.blue 3 6) (b6_10 : G.blue 6 10) (b5_7 : G.blue 5 7) (b2_11 : G.blue 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · rcases e2 G with r0_4|b0_4
    · rcases e16 G with r1_8|b1_8
      · rcases e58 G with r9_10|b9_10
        · rcases e35 G with r3_11|b3_11
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 111669153134625 0 1 5 4 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 132560743064865 0 1 7 6 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 70738120356465 0 2 3 11 9 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) (r4_0 G r0_4))
                · exact Or.inr (fast10 184272724107520 2 3 4 5 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11))
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 507939193425 0 2 6 7 1 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
            · rcases e33 G with r3_9|b3_9
              · rcases e5 G with r0_7|b0_7
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 298910233185 0 2 3 9 8 1 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 507888874065 0 2 3 7 1 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 276581397105 0 2 3 9 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
                      · exact Or.inr (fast10 186334308409600 2 3 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 111325561303665 0 2 3 9 10 11 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_1 G r1_11) r1_5 (r5_4 G) (r4_0 G r0_4))
                  · exact Or.inr (fast10 57177382876705 0 1 11 10 6 2 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 186333704577280 2 6 7 5 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
        · exact Or.inr (fast10 186398732919040 2 3 4 5 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
      · rcases e11 G with r1_3|b1_3
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 483338114625 0 4 5 1 3 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 443732800065 0 2 3 1 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
            · exact Or.inr (fast10 150646150227745 0 1 8 5 4 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
        · rcases e3 G with r0_5|b0_5
          · rcases e38 G with r4_8|b4_8
            · rcases e1 G with r0_3|b0_3
              · rcases e58 G with r9_10|b9_10
                · rcases e9 G with r0_11|b0_11
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 298776404865 0 3 2 9 8 4 5 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5) r1_7 (r7_0 G r0_7))
                    · exact Or.inr (fast10 94560811758625 0 1 3 2 11 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
                  · exact Or.inr (fast10 185853558403105 0 1 3 4 5 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 132604267536400 1 3 4 5 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
              · exact Or.inr (fast10 92373850365985 0 1 8 10 11 6 7 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
            · exact Or.inr (fast10 75911240688400 1 3 2 11 10 6 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_1 G b1_8))
          · exact Or.inr (fast10 94588210066465 0 1 3 2 11 10 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · rcases e17 G with r1_9|b1_9
      · rcases e11 G with r1_3|b1_3
        · rcases e6 G with r0_8|b0_8
          · rcases e18 G with r1_10|b1_10
            · rcases e39 G with r4_9|b4_9
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 76484785484385 0 2 3 11 10 1 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 590395486785 0 2 3 1 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 589541343825 0 2 6 7 1 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 113593298487585 0 1 5 4 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                          · rcases e10 G with r1_2|b1_2
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 92947394986545 0 2 1 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 345580538145 0 1 5 4 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 344477567265 0 1 7 6 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e19 G with r1_11|b1_11
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 130330787119665 0 2 1 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                        · rcases e33 G with r3_9|b3_9
                                          · rcases e37 G with r4_7|b4_7
                                            · exact Or.inl (fast9 482482620705 0 1 5 4 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e46 G with r5_10|b5_10
                                              · exact Or.inl (fast9 57655646652705 0 1 11 10 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e58 G with r9_10|b9_10
                                                · rcases e14 G with r1_6|b1_6
                                                  · rcases e54 G with r7_10|b7_10
                                                    · exact Or.inl (fast9 111532834851105 0 1 6 7 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                                    · rcases e55 G with r7_11|b7_11
                                                      · exact Or.inl (fast9 95040160434465 0 1 6 7 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                                      · rcases e5 G with r0_7|b0_7
                                                        · exact Or.inl (fast9 483592122945 0 2 3 1 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                                        · exact Or.inr (fast10 113286896043265 0 4 5 3 2 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                                  · exact Or.inr (fast10 131942529521185 0 1 6 7 3 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 186398732919040 2 3 4 5 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                                          · exact Or.inr (fast10 186042505765120 2 3 9 8 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11))
                                      · exact Or.inr (fast10 59375902938145 0 1 11 2 3 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 186334308409600 2 3 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                            · exact Or.inr (fast10 5525602976545 0 1 2 3 10 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 92372005975585 0 1 8 10 11 2 3 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 184272724107520 2 3 4 5 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11))
              · exact Or.inr (fast10 186333990887680 2 3 6 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
            · exact Or.inr (fast10 73669554103585 0 1 10 11 2 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 150677203609345 0 4 5 7 6 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · exact Or.inr (fast10 94560275018785 0 1 3 2 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 129965794957345 0 1 9 8 6 10 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_0 G b0_4))
  · exact Or.inr (fast10 186261327520000 2 3 4 5 7 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_2 G b2_11))

theorem b910_281 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (b6_11 : G.blue 6 11) (r1_5 : G.red 1 5) (b6_8 : G.blue 6 8) (b0_9 : G.blue 0 9) (r2_11 : G.red 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e11 G with r1_3|b1_3
  · rcases e40 G with r4_10|b4_10
    · rcases e50 G with r6_10|b6_10
      · exact Or.inl (fast9 6048194103585 0 1 7 6 10 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
      · rcases e57 G with r8_11|b8_11
        · exact Or.inl (fast9 111630498400545 0 1 5 4 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
        · rcases e10 G with r1_2|b1_2
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 57692423258640 1 2 11 10 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
            · rcases e3 G with r0_5|b0_5
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 76416871172385 0 1 7 11 10 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e1 G with r0_3|b0_3
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 57690007376385 0 2 11 10 4 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 76446132732705 0 1 2 11 10 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 57655647639585 0 1 11 10 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 129743181944865 0 1 7 5 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                            · exact Or.inr (fast10 53503823675425 0 1 11 6 7 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 74394571866145 0 1 10 11 7 6 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 148434947803425 0 1 7 6 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · exact Or.inr (fast10 132668943704065 0 3 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 76416065878305 0 1 3 11 10 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                · exact Or.inr (fast10 95286116696065 0 5 4 3 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 149160020230945 0 1 2 3 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
    · rcases e43 G with r5_7|b5_7
      · rcases e50 G with r6_10|b6_10
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 111631367407905 0 1 7 6 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
          · rcases e10 G with r1_2|b1_2
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 113458410750480 1 2 9 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 148435516983585 0 1 4 5 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                · rcases e31 G with r3_7|b3_7
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 111639957341985 0 1 7 6 10 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 113540010616080 1 3 8 9 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 113527128851745 0 1 5 9 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 113475588195600 1 5 9 8 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                          · exact Or.inr (fast10 148462675117345 0 1 4 3 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 132668687859745 0 1 4 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 132667345814305 0 1 2 3 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · rcases e10 G with r1_2|b1_2
          · rcases e57 G with r8_11|b8_11
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 111631571880225 0 1 5 7 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 151075479892545 0 2 3 1 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 113546053585185 0 1 5 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e23 G with r2_7|b2_7
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 111630499383585 0 1 4 5 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 158846486065680 1 2 3 6 7 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) r8_11 (r11_1 G r1_11))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 53139354945825 0 1 11 8 9 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 74103225583905 0 1 10 11 8 9 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_2 G r2_7) (r2_0 G r0_2))
                                · exact Or.inr (fast10 4024523122465 0 1 10 5 4 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 105852022425360 1 4 5 9 8 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_2 G r2_11) r2_6 (r6_7 G) (r7_1 G r1_7))
                            · exact Or.inr (fast10 57900588689185 0 1 11 10 4 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 111630499383585 0 1 4 5 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · exact Or.inr (fast10 11146859410945 0 9 8 6 7 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 132311572023585 0 1 7 5 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                      · exact Or.inr (fast10 7324932719905 0 1 4 3 2 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e12 G with r1_4|b1_4
              · rcases e54 G with r7_10|b7_10
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 148732036253985 0 1 5 9 8 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 148710645303585 0 1 5 9 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 129743718684705 0 1 4 5 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e17 G with r1_9|b1_9
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 75868033550625 0 1 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 94560017647905 0 1 4 5 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 92939608918305 0 1 7 10 11 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · exact Or.inr (fast10 95283925426945 0 3 2 6 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 132166177103905 0 1 9 8 7 6 11 10 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_0 G b0_3))
                        · exact Or.inr (fast10 95286118785025 0 3 4 5 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e1 G with r0_3|b0_3
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 130085973891105 0 1 4 5 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 436097528865 0 1 3 2 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 362796847905 0 1 2 8 9 5 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 482483607585 0 1 4 5 7 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 132302178915105 0 1 2 8 9 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 443510986785 0 1 6 7 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 92874379137825 0 1 2 10 11 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                      · rcases e55 G with r7_11|b7_11
                                        · exact Or.inl (fast9 113251044268065 0 1 4 5 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 95284974026785 0 1 6 7 11 10 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 149159969838625 0 1 6 4 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 516811690785 0 1 2 6 7 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 93085671849985 0 6 7 10 11 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 132667284996865 0 6 2 3 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e14 G with r1_6|b1_6
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 75868576686945 0 3 2 11 10 1 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 277433688945 0 3 2 9 5 4 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 9305736824065 0 5 4 3 2 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 6224532109345 0 1 6 7 10 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 4025542408225 0 1 10 7 6 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 581519477025 0 1 4 5 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e17 G with r1_9|b1_9
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 148794853493025 0 1 4 8 9 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 589860713505 0 1 3 2 7 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 363048483105 0 1 3 8 9 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 148778545842465 0 1 7 6 9 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                      · rcases e14 G with r1_6|b1_6
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 148847515928865 0 1 6 7 5 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                          · rcases e16 G with r1_8|b1_8
                                            · exact Or.inl (fast9 95147256710160 1 6 7 2 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_1 G r1_8))
                                            · rcases e21 G with r2_5|b2_5
                                              · rcases e55 G with r7_11|b7_11
                                                · exact Or.inl (fast9 95108887218465 0 1 6 7 11 10 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                                · exact Or.inr (fast10 132230853271585 0 1 8 9 6 7 11 10 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_0 G b0_3))
                                              · exact Or.inr (fast10 6611372845345 0 1 8 6 7 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                        · rcases e21 G with r2_5|b2_5
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 111704100833040 1 7 6 5 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_1 G r1_9))
                                            · exact Or.inr (fast10 6224532109345 0 1 6 7 10 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 6619677567265 0 1 6 7 8 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 57901897449505 0 1 11 10 7 6 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 149161077252865 0 3 2 7 6 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 132166177103905 0 1 9 8 7 6 11 10 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_0 G b0_3))
                        · exact Or.inr (fast10 111778793201665 0 3 4 5 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 149161618120705 0 3 4 5 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
              · rcases e22 G with r2_6|b2_6
                · rcases e31 G with r3_7|b3_7
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 590112371745 0 1 3 2 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 362796824865 0 1 3 8 9 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e26 G with r2_10|b2_10
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 131942474725665 0 1 3 7 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 371791967265 0 1 3 2 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 95041460646945 0 1 3 2 11 10 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) r5_7 (r7_0 G r0_7))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 111534135063585 0 1 3 2 10 11 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) r5_7 (r7_0 G r0_7))
                                    · rcases e30 G with r3_6|b3_6
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 148435485341985 0 1 3 6 7 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 298083977505 0 1 5 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 111778793193505 0 1 4 5 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                      · rcases e21 G with r2_5|b2_5
                                        · rcases e54 G with r7_10|b7_10
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 132240167142945 0 1 5 9 8 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 93084927096865 0 1 4 10 11 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 149161613934625 0 1 4 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 9522064352545 0 1 4 5 2 3 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 111566879983905 0 1 7 5 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 132378022592545 0 1 4 3 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 148462675117345 0 1 4 3 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 76592745775105 0 7 6 11 10 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 130468355982625 0 1 4 3 2 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 9523670762785 0 1 4 3 2 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 149161362276385 0 1 4 3 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 149160020100385 0 1 4 3 2 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 132667345814305 0 1 2 3 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · rcases e10 G with r1_2|b1_2
        · rcases e12 G with r1_4|b1_4
          · rcases e1 G with r0_3|b0_3
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 113527128982800 1 4 5 9 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
              · rcases e24 G with r2_8|b2_8
                · rcases e19 G with r1_11|b1_11
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 132284997146145 0 1 4 5 9 2 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151002464585505 0 1 4 5 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 76381704721185 0 1 2 11 10 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 516560032545 0 1 2 7 6 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 92875178153505 0 1 7 10 11 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 371670058785 0 1 4 5 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 516208038945 0 1 7 2 4 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 9522785908225 0 6 7 5 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 11146859410945 0 9 8 6 7 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 169477134434305 0 9 8 3 4 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 62299916664865 0 1 11 6 7 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · rcases e8 G with r0_10|b0_10
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 150907976557425 0 3 2 9 5 4 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 62299916664865 0 1 11 6 7 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 11147746366465 0 9 8 2 3 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 132668692045825 0 3 4 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 132668692037665 0 1 4 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 727869375265 0 1 2 3 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
  · rcases e37 G with r4_7|b4_7
    · rcases e46 G with r5_10|b5_10
      · rcases e55 G with r7_11|b7_11
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 92360707967265 0 1 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
          · rcases e10 G with r1_2|b1_2
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 92940411078945 0 1 5 10 11 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 76416871172385 0 1 7 11 10 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                · exact Or.inr (fast10 111778789077025 0 1 3 4 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 132667345814305 0 1 2 3 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 132668939579425 0 1 3 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 130468361285665 0 1 3 4 5 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 132668687921185 0 1 3 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_282 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (b6_11 : G.blue 6 11) (r1_5 : G.red 1 5) (b6_8 : G.blue 6 8) (b0_9 : G.blue 0 9) (b2_11 : G.blue 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e14 G with r1_6|b1_6
    · rcases e11 G with r1_3|b1_3
      · rcases e5 G with r0_7|b0_7
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 92909545589025 0 1 7 10 11 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 132313178453025 0 1 3 2 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
            · rcases e3 G with r0_5|b0_5
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 9142113088545 0 1 3 2 9 5 4 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_0 G r0_7))
                · rcases e12 G with r1_4|b1_4
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 132218692330785 0 1 5 9 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 517818626625 0 2 3 1 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 277433688945 0 3 2 9 5 4 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 76594417115905 0 3 2 11 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 132667345814305 0 1 2 3 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 298083977505 0 1 5 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 106281230877985 0 1 4 3 2 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 132667312133665 0 1 4 6 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e31 G with r3_7|b3_7
                · rcases e52 G with r7_8|b7_8
                  · rcases e18 G with r1_10|b1_10
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 9142113088545 0 1 3 2 9 5 4 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_0 G r0_7))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 132287414940705 0 1 3 2 9 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 298083977505 0 1 5 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 132667314230785 0 5 4 6 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 74393263236385 0 1 10 11 2 3 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 106281232975105 0 5 4 3 2 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 132668689956865 0 5 4 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 132667832292865 0 7 6 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · rcases e47 G with r5_11|b5_11
        · exact Or.inl (fast9 111601561635105 0 1 6 7 10 11 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
        · exact Or.inr (fast10 88686920676385 0 1 3 2 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 132667295421985 0 1 6 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
  · rcases e11 G with r1_3|b1_3
    · rcases e2 G with r0_4|b0_4
      · rcases e18 G with r1_10|b1_10
        · rcases e5 G with r0_7|b0_7
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 277431346545 0 4 5 9 2 3 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) (r7_0 G r0_7))
            · exact Or.inr (fast10 132667295421985 0 1 6 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 132667832292865 0 7 6 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 74393263236385 0 1 10 11 2 3 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 95285862872065 0 4 3 2 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 97484852442145 0 1 3 2 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_283 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (b6_11 : G.blue 6 11) (b1_5 : G.blue 1 5) (r0_8 : G.red 0 8) (r3_9 : G.red 3 9) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · rcases e40 G with r4_10|b4_10
    · exact Or.inl (fast9 6048194103585 0 1 7 6 10 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
    · rcases e47 G with r5_11|b5_11
      · exact Or.inl (fast9 111601309976865 0 1 7 6 10 11 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
      · rcases e35 G with r3_11|b3_11
        · exact Or.inl (fast9 111601302665505 0 1 7 6 10 11 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
        · rcases e5 G with r0_7|b0_7
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 113458410750465 0 2 9 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 111631367407905 0 1 7 6 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
              · rcases e10 G with r1_2|b1_2
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 113595845198625 0 1 2 3 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 8042735223585 0 1 2 3 9 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 384521405985 0 1 4 5 9 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167423848219425 0 1 2 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 6086841103905 0 1 7 6 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 184271280297505 0 1 5 4 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 10112366298465 0 8 9 3 2 1 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_1 G r1_2) r1_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 169906309169185 0 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e43 G with r5_7|b5_7
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167402378625825 0 1 2 9 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_5 G r5_9) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 384271663905 0 1 2 3 9 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) r5_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 176574816343585 0 1 5 4 3 2 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 59672573190400 2 3 11 9 8 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6))
                · rcases e7 G with r0_9|b0_9
                  · rcases e52 G with r7_8|b7_8
                    · rcases e31 G with r3_7|b3_7
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57794774468385 0 1 11 10 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 384403994145 0 1 4 5 9 2 3 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 r7_8 (r8_0 G r0_8))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 111670022145825 0 1 7 6 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167423848231425 0 2 3 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 111532583192865 0 1 7 6 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 5979473217825 0 1 7 6 10 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 184271283503905 0 1 2 3 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                                      · exact Or.inr (fast10 134728835744545 0 1 2 3 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                                  · exact Or.inr (fast10 186332962177825 0 1 2 3 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186334555943440 1 2 3 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                      · rcases e17 G with r1_9|b1_9
                        · rcases e8 G with r0_10|b0_10
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 111670022145825 0 1 7 6 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 10185380746785 0 1 8 9 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 150677208052240 1 2 3 7 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                          · exact Or.inr (fast10 169326242382625 0 1 2 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 141464503202320 1 2 3 7 6 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 75894096474640 1 2 3 11 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                  · exact Or.inr (fast10 132667251442465 0 1 2 3 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 6086841103905 0 1 7 6 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
            · exact Or.inr (fast10 148436908529185 0 1 5 4 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
  · rcases e24 G with r2_8|b2_8
    · rcases e37 G with r4_7|b4_7
      · exact Or.inl (fast9 451782408225 0 1 7 4 5 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_0 G r0_8))
      · rcases e9 G with r0_11|b0_11
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 167470176863265 0 1 7 2 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 158742804452385 0 1 7 2 3 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 167538896950305 0 1 7 2 3 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e22 G with r2_6|b2_6
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 167560364454945 0 1 7 2 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 451849254945 0 1 7 6 5 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_0 G r0_8))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 167342210286705 0 8 9 2 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 92948192589345 0 1 7 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e32 G with r3_8|b3_8
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 158699046008865 0 1 4 5 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 167633378890785 0 1 7 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 580702463265 0 1 7 6 2 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 158699914033185 0 1 7 6 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
                                      · rcases e16 G with r1_8|b1_8
                                        · rcases e38 G with r4_8|b4_8
                                          · exact Or.inl (fast9 645059269665 0 1 7 2 3 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                                          · rcases e35 G with r3_11|b3_11
                                            · exact Or.inl (fast9 158837352989985 0 1 7 6 2 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                                            · rcases e10 G with r1_2|b1_2
                                              · rcases e55 G with r7_11|b7_11
                                                · exact Or.inl (fast9 158619702154785 0 1 8 9 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                                · exact Or.inr (fast10 150995860652065 0 1 4 8 9 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 150634831889185 0 1 2 3 4 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 150922561257505 0 1 8 9 6 7 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 589290669345 0 1 7 6 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 167607676200225 0 1 7 6 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 481917756705 0 1 7 6 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 158811591566625 0 1 7 6 2 3 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 76308687784225 0 1 5 11 10 9 8 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_0 G b0_4))
                                      · exact Or.inr (fast10 10475596440865 0 1 5 4 2 3 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 10478113023265 0 1 5 4 2 3 8 9 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_0 G b0_7))
                        · exact Or.inr (fast10 132668691054625 0 1 5 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 346151937825 0 1 4 5 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e8 G with r0_10|b0_10
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 151046222533665 0 1 7 2 3 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 151067690038305 0 1 7 2 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 151076279964705 0 1 7 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e1 G with r0_3|b0_3
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 451784758305 0 1 7 2 3 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                                        · rcases e53 G with r7_9|b7_9
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 150909665423985 0 2 3 9 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7) r1_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e18 G with r1_10|b1_10
                                              · exact Or.inl (fast9 167402339840625 0 2 3 9 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e2 G with r0_4|b0_4
                                                · exact Or.inl (fast9 481917756705 0 1 7 6 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                                · rcases e58 G with r9_10|b9_10
                                                  · exact Or.inl (fast9 167607676200225 0 1 7 6 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e29 G with r3_5|b3_5
                                                    · exact Or.inl (fast9 589290300705 0 1 7 6 2 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                                                    · exact Or.inr (fast10 113252251616545 0 1 5 3 2 11 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 182009813213440 2 3 4 5 10 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_2 G b2_11))
                                      · exact Or.inr (fast10 148435516041505 0 1 5 4 7 6 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 179583162261760 2 3 10 8 9 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_2 G b2_11))
                            · exact Or.inr (fast10 134141864876065 0 1 5 4 7 6 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 132667248236065 0 1 5 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 131944234112545 0 1 5 4 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                · rcases e7 G with r0_9|b0_9
                  · rcases e32 G with r3_8|b3_8
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 451849258785 0 1 7 6 5 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_0 G r0_8))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 167560364454945 0 1 7 2 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e17 G with r1_9|b1_9
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 167350984791585 0 1 9 8 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 507620447265 0 1 7 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 158837294257185 0 1 7 2 3 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 75868856280865 0 1 5 11 10 3 2 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                              · exact Or.inr (fast10 150635898230305 0 1 5 4 3 2 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                          · exact Or.inr (fast10 132667347780880 1 5 4 3 2 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                    · rcases e17 G with r1_9|b1_9
                      · rcases e4 G with r0_6|b0_6
                        · rcases e8 G with r0_10|b0_10
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 151046248748145 0 6 7 2 3 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 185852984784400 1 5 4 7 6 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                          · exact Or.inr (fast10 11035217266465 0 1 5 4 7 6 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 b8_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 94588235974945 0 1 5 4 11 10 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 132667347780880 1 5 4 3 2 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (fast10 9522063365665 0 1 5 4 3 2 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · rcases e49 G with r6_9|b6_9
          · rcases e21 G with r2_5|b2_5
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 590142965025 0 1 4 5 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 383130830625 0 1 7 6 9 5 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_0 G r0_8))
                · rcases e26 G with r2_10|b2_10
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 113632822167585 0 1 7 6 9 11 10 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_0 G r0_8))
                    · exact Or.inr (fast10 184272723116065 0 1 5 4 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 383132239905 0 1 7 6 9 4 5 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_0 G r0_8))
                    · exact Or.inr (fast10 186186835720225 0 1 5 4 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 185819481920545 0 1 5 2 3 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186334307418145 0 1 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e4 G with r0_6|b0_6
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 345900279585 0 1 4 5 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
        · rcases e9 G with r0_11|b0_11
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 167470176863265 0 1 7 2 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e31 G with r3_7|b3_7
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 167538896950305 0 1 7 2 3 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 158742804452385 0 1 7 2 3 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 589760443425 0 1 3 2 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 74013174953505 0 1 10 11 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 92773592086305 0 1 3 10 11 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 130331856352545 0 1 3 7 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 589492008225 0 1 3 7 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_2 G r2_7) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 158910333867105 0 6 7 2 3 1 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 113293807290640 1 5 4 7 6 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_1 G b1_8))
                                  · exact Or.inr (fast10 95283916797985 0 1 4 6 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 169831733347600 1 5 4 3 2 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_1 G b1_10))
                        · rcases e43 G with r5_7|b5_7
                          · rcases e30 G with r3_6|b3_6
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 580899977505 0 1 3 7 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 167470174336545 0 1 7 5 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 144699180785920 2 3 10 5 4 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                            · exact Or.inr (fast10 149096625414400 2 3 6 7 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                          · exact Or.inr (fast10 149096941953280 2 3 4 5 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e58 G with r9_10|b9_10
                        · rcases e52 G with r7_8|b7_8
                          · rcases e49 G with r6_9|b6_9
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 167470237251105 0 1 7 6 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 113800409797665 0 1 7 2 3 11 10 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_0 G r0_6))
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 167607884132865 0 2 3 7 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 111070130283280 1 3 2 8 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_1 G b1_5))
                            · exact Or.inr (fast10 148794958750480 1 3 2 8 9 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
                          · exact Or.inr (fast10 148452703544080 1 3 2 8 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
                        · exact Or.inr (fast10 130103294632720 1 3 2 8 9 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                      · exact Or.inr (fast10 9158609412880 1 3 2 8 9 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5))
              · rcases e19 G with r1_11|b1_11
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150849452000625 0 8 9 3 2 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_1 G r1_7) r1_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 11035468920865 0 1 5 4 6 7 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 185853236438800 1 5 4 6 7 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_1 G b1_11))
          · rcases e30 G with r3_6|b3_6
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 413278701345 0 1 7 4 5 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_0 G r0_6))
              · rcases e58 G with r9_10|b9_10
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 113838913508385 0 1 7 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 589290296865 0 1 7 6 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 185819481920545 0 1 5 2 3 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186397289109025 0 1 5 4 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 185851912152865 0 1 5 4 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 167156003395105 0 1 5 4 3 2 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))

theorem b910_284 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (b6_11 : G.blue 6 11) (b1_5 : G.blue 1 5) (_r0_8 : G.red 0 8) (r3_9 : G.red 3 9) (b2_7 : G.blue 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · rcases e16 G with r1_8|b1_8
    · rcases e55 G with r7_11|b7_11
      · exact Or.inl (fast9 150931324809825 0 2 3 9 8 1 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_7 r7_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e50 G with r6_10|b6_10
        · exact Or.inl (fast9 10193970672225 0 2 3 9 8 1 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) r6_10 (r10_0 G r0_10))
        · rcases e4 G with r0_6|b0_6
          · rcases e9 G with r0_11|b0_11
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 158764312821825 0 6 7 1 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
              · rcases e17 G with r1_9|b1_9
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 10330243072065 0 6 7 1 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 158764304992065 0 6 7 1 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 167560397981505 0 6 7 1 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e1 G with r0_3|b0_3
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 151067730903105 0 6 7 1 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e49 G with r6_9|b6_9
                              · rcases e5 G with r0_7|b0_7
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 150977562830625 0 1 7 6 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 167470237251105 0 1 7 6 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e39 G with r4_9|b4_9
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 167470244954145 0 1 7 6 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e2 G with r0_4|b0_4
                                          · rcases e29 G with r3_5|b3_5
                                            · exact Or.inl (fast9 344478807585 0 1 7 6 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                            · rcases e59 G with r9_11|b9_11
                                              · rcases e21 G with r2_5|b2_5
                                                · exact Or.inl (fast9 344478803745 0 1 7 6 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                                · rcases e42 G with r5_6|b5_6
                                                  · exact Or.inl (fast9 481914427425 0 1 7 6 5 4 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                                  · rcases e53 G with r7_9|b7_9
                                                    · rcases e30 G with r3_6|b3_6
                                                      · exact Or.inl (fast9 481917752865 0 1 7 6 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                                      · rcases e22 G with r2_6|b2_6
                                                        · exact Or.inl (fast9 481917756705 0 1 7 6 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                                        · rcases e20 G with r2_4|b2_4
                                                          · exact Or.inl (fast9 344476588065 0 1 7 6 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                                          · rcases e58 G with r9_10|b9_10
                                                            · rcases e11 G with r1_3|b1_3
                                                              · exact Or.inl (fast9 482488169025 0 2 3 1 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                                              · rcases e3 G with r0_5|b0_5
                                                                · rcases e10 G with r1_2|b1_2
                                                                  · exact Or.inl (fast9 482489148225 0 3 2 1 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                                                  · rcases e52 G with r7_8|b7_8
                                                                    · rcases e38 G with r4_8|b4_8
                                                                      · exact Or.inl (fast9 499028170785 0 1 7 8 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                                                      · exact Or.inr (fast10 113285477773840 1 2 3 6 7 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))
                                                                    · exact Or.inr (fast10 148461259928080 1 2 3 6 7 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
                                                                · exact Or.inr (fast10 150635083543585 0 1 3 2 4 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                                            · rcases e44 G with r5_8|b5_8
                                                              · rcases e32 G with r3_8|b3_8
                                                                · exact Or.inl (fast9 374543573025 0 1 7 6 9 3 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) r3_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                                                · exact Or.inr (fast10 181709739270400 2 3 8 9 10 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_2 G b2_11))
                                                              · exact Or.inr (fast10 184054788071680 2 3 4 5 8 9 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_2 G b2_11))
                                                    · exact Or.inr (fast10 186334560067840 2 3 4 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                                              · exact Or.inr (fast10 146744692384000 2 3 4 5 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                                          · exact Or.inr (fast10 92361279039265 0 1 5 10 11 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 144399643582720 2 3 10 8 9 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                                · exact Or.inr (fast10 148436908529185 0 1 5 4 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 99546189472000 2 3 4 5 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_2 G b2_10))
                          · exact Or.inr (fast10 167127465371425 0 1 5 4 6 7 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                        · exact Or.inr (fast10 9523640403745 0 1 5 4 6 7 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 9523672859920 1 5 4 3 2 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
            · exact Or.inr (fast10 185819481789985 0 1 5 4 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 150635143255585 0 1 5 4 3 2 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
    · exact Or.inr (fast10 150677773042960 1 5 4 3 2 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
  · exact Or.inr (fast10 169326807373345 0 1 5 4 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_285 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (b6_11 : G.blue 6 11) (b1_5 : G.blue 1 5) (r0_8 : G.red 0 8) (b3_9 : G.blue 3 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e55 G with r7_11|b7_11
  · rcases e4 G with r0_6|b0_6
    · rcases e40 G with r4_10|b4_10
      · exact Or.inl (fast9 76416871172385 0 1 7 11 10 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
      · rcases e10 G with r1_2|b1_2
        · rcases e1 G with r0_3|b0_3
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 123422484333345 0 1 2 9 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 130019553706785 0 1 2 9 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 589760439105 0 3 2 1 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e21 G with r2_5|b2_5
                  · rcases e27 G with r2_11|b2_11
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 130088272134945 0 1 2 5 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 123435368842785 0 1 8 9 5 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 150849825277185 0 8 9 5 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 132602923271440 1 5 4 3 2 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                          · exact Or.inr (fast10 169614567165985 0 1 8 9 3 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 181645062119680 2 3 9 8 10 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_2 G b2_11))
                  · exact Or.inr (fast10 111276288712960 2 3 9 8 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5))
          · exact Or.inr (fast10 113902620024865 0 1 5 4 6 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
        · exact Or.inr (fast10 130038870127120 1 2 3 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
    · exact Or.inr (fast10 167568320253985 0 1 5 4 3 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
  · rcases e11 G with r1_3|b1_3
    · rcases e4 G with r0_6|b0_6
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 589256742465 0 6 7 1 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_3 (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
        · exact Or.inr (fast10 111276037054720 2 3 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
      · exact Or.inr (fast10 167568320253985 0 1 5 4 3 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
    · exact Or.inr (fast10 111276037054480 1 3 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))

theorem b910_286 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (b6_11 : G.blue 6 11) (b1_5 : G.blue 1 5) (b0_8 : G.blue 0 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e31 G with r3_7|b3_7
  · rcases e55 G with r7_11|b7_11
    · rcases e22 G with r2_6|b2_6
      · rcases e40 G with r4_10|b4_10
        · exact Or.inl (fast9 76416871172385 0 1 7 11 10 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
        · rcases e33 G with r3_9|b3_9
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 481917756705 0 1 7 6 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 345615067425 0 1 4 5 9 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
              · rcases e26 G with r2_10|b2_10
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 70850592475425 0 1 7 11 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 130396012430625 0 1 7 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 76348150286625 0 1 7 11 10 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e49 G with r6_9|b6_9
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 74287230773025 0 1 10 11 7 3 2 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_6 r6_9 (r9_0 G r0_9))
                              · rcases e53 G with r7_9|b7_9
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 130361661080865 0 1 7 3 2 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 76485717157665 0 1 7 11 10 3 2 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 r6_9 (r9_0 G r0_9))
                                    · rcases e23 G with r2_7|b2_7
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e52 G with r7_8|b7_8
                                          · rcases e8 G with r0_10|b0_10
                                            · exact Or.inl (fast9 151115035329825 0 1 7 3 2 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e50 G with r6_10|b6_10
                                              · exact Or.inl (fast9 149053451027745 0 1 7 3 2 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                              · rcases e11 G with r1_3|b1_3
                                                · exact Or.inl (fast9 111671162975265 0 1 3 2 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                                                · rcases e39 G with r4_9|b4_9
                                                  · rcases e43 G with r5_7|b5_7
                                                    · exact Or.inl (fast9 132354522024225 0 1 7 5 4 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                                    · exact Or.inr (fast10 167170450665505 0 1 3 4 5 7 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                                  · rcases e30 G with r3_6|b3_6
                                                    · exact Or.inl (fast9 149053417477665 0 1 7 6 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                    · exact Or.inr (fast10 111712174354465 0 1 3 6 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 129787875315745 0 1 5 4 3 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_0 G b0_8))
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 76485591762465 0 1 7 11 10 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                          · exact Or.inr (fast10 149095498147105 0 1 5 4 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 150677770945825 0 1 4 3 2 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                · exact Or.inr (fast10 111714368684065 0 1 4 5 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 95211908773665 0 1 3 7 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 130403936776225 0 1 3 4 5 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_0 G b0_8))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 95177599387425 0 1 6 7 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 75909309106465 0 1 6 11 10 5 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_0 G b0_8))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e30 G with r3_6|b3_6
                        · rcases e43 G with r5_7|b5_7
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 132311567845665 0 1 7 3 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 132230768777505 0 1 8 9 3 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 132302984186145 0 1 7 8 9 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 76348150286625 0 1 7 11 10 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e53 G with r7_9|b7_9
                                        · rcases e37 G with r4_7|b4_7
                                          · rcases e10 G with r1_2|b1_2
                                            · rcases e3 G with r0_5|b0_5
                                              · exact Or.inl (fast9 581524538145 0 1 2 3 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                              · rcases e8 G with r0_10|b0_10
                                                · exact Or.inl (fast9 150978575745825 0 1 2 3 9 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                                · rcases e9 G with r0_11|b0_11
                                                  · exact Or.inl (fast9 158675426034465 0 1 2 3 9 5 4 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_7 r7_11 (r11_0 G r0_11))
                                                  · rcases e18 G with r1_10|b1_10
                                                    · exact Or.inl (fast9 74184017340705 0 1 10 11 7 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                                    · rcases e5 G with r0_7|b0_7
                                                      · rcases e19 G with r1_11|b1_11
                                                        · exact Or.inl (fast9 53258674866465 0 1 11 7 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                                        · rcases e11 G with r1_3|b1_3
                                                          · exact Or.inl (fast9 436215493665 0 1 3 2 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_0 G r0_7))
                                                          · rcases e20 G with r2_4|b2_4
                                                            · exact Or.inl (fast9 414872531745 0 1 2 4 5 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_6 (r6_7 G) (r7_0 G r0_7))
                                                            · exact Or.inr (fast10 149159925855265 0 1 3 2 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 149160511930465 0 7 6 4 5 1 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 149159925859105 0 1 2 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 132668691054625 0 1 5 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 111714368684065 0 1 4 5 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 76592155359265 0 1 5 11 10 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 141465066095905 0 1 4 3 2 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 132668692037665 0 1 4 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 132667348897825 0 1 5 4 3 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 111778792210465 0 1 5 4 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e32 G with r3_8|b3_8
                  · rcases e59 G with r9_11|b9_11
                    · rcases e43 G with r5_7|b5_7
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 74248441850145 0 1 10 11 7 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 151115001783585 0 1 7 6 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 111532520278305 0 1 7 5 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 106034962467105 0 1 7 5 4 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 237670271265 0 1 9 5 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 370294167585 0 1 7 5 9 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 93020409439105 0 3 2 10 11 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 148477173847585 0 1 5 4 3 2 10 11 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 111714367701025 0 1 5 4 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 113250859128865 0 1 5 7 6 11 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_0 G b0_4))
                    · exact Or.inr (fast10 149095498143265 0 1 5 4 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 113292734666785 0 1 5 4 6 11 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_0 G b0_8))
          · rcases e34 G with r3_10|b3_10
            · rcases e53 G with r7_9|b7_9
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 74150620504320 2 3 10 11 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                · rcases e21 G with r2_5|b2_5
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 75867116627745 0 1 7 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 113538802682145 0 1 8 9 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 111631300315425 0 1 7 3 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e4 G with r0_6|b0_6
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 345900283425 0 1 4 5 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 516358685985 0 1 7 3 2 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 371669889825 0 1 2 5 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e20 G with r2_4|b2_4
                                        · rcases e1 G with r0_3|b0_3
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 94560302691105 0 1 2 5 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_0 G r0_6))
                                            · rcases e46 G with r5_10|b5_10
                                              · exact Or.inl (fast9 5980899263265 0 1 2 3 10 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_5 G r5_10) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                              · rcases e59 G with r9_11|b9_11
                                                · exact Or.inl (fast9 111534009238305 0 1 2 3 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                                · rcases e5 G with r0_7|b0_7
                                                  · rcases e52 G with r7_8|b7_8
                                                    · exact Or.inl (fast9 444534657825 0 1 2 4 5 9 8 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_0 G r0_3))
                                                    · exact Or.inr (fast10 92803660644385 0 1 5 10 11 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 148806272499745 0 1 4 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 113902620024865 0 1 5 4 6 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 3781876008225 0 1 10 3 2 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_5 r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                          · exact Or.inr (fast10 74328788338465 0 1 10 11 6 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 95219492292385 0 1 4 6 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 151002578305825 0 1 2 3 9 8 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                            · exact Or.inr (fast10 167568320253985 0 1 5 4 3 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                        · exact Or.inr (fast10 663122904865 0 1 5 4 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e52 G with r7_8|b7_8
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 345900283425 0 1 4 5 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 113611280255265 0 1 7 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 151157083432225 0 1 4 5 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                      · exact Or.inr (fast10 132166187557120 2 3 9 8 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5))
                    · exact Or.inr (fast10 167568319992865 0 1 5 2 3 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
              · exact Or.inr (fast10 111714367701025 0 1 5 4 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 113911209951265 0 1 5 4 6 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_3 G b3_10) b3_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 150676163548705 0 1 5 4 3 2 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
    · rcases e8 G with r0_10|b0_10
      · rcases e22 G with r2_6|b2_6
        · rcases e58 G with r9_10|b9_10
          · rcases e33 G with r3_9|b3_9
            · rcases e10 G with r1_2|b1_2
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 151076279960865 0 1 7 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 150976697156385 0 1 2 3 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 10446710391585 0 1 2 3 7 4 5 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 r9_10 (r10_0 G r0_10))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 10476297672225 0 1 7 6 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 151046282310945 0 1 7 6 2 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 123189949925665 0 1 5 4 6 7 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 150678025818145 0 1 5 4 3 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
              · exact Or.inr (fast10 150678022734625 0 1 2 3 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
            · rcases e27 G with r2_11|b2_11
              · rcases e21 G with r2_5|b2_5
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 10476331222305 0 1 7 3 2 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 9897588786465 0 1 4 5 2 6 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_0 G r0_10))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 10308799203105 0 1 7 6 5 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 10446173521185 0 1 7 3 2 4 5 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_9 r9_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 111276036071680 2 3 9 8 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                    · exact Or.inr (fast10 129787623657505 0 1 5 4 3 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 111276037054720 2 3 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
              · exact Or.inr (fast10 106214628558625 0 1 5 4 6 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 132604518203425 0 1 5 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 150676163548705 0 1 5 4 3 2 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
      · rcases e48 G with r6_8|b6_8
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (fast9 434671978785 0 1 7 6 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 434671487265 0 1 7 6 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 169327059158305 0 1 5 3 2 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e33 G with r3_9|b3_9
          · rcases e22 G with r2_6|b2_6
            · rcases e32 G with r3_8|b3_8
              · rcases e59 G with r9_11|b9_11
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 132375992355105 0 1 7 3 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                  · exact Or.inr (fast10 148477173847585 0 1 5 4 3 2 10 11 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 134730527014945 0 1 5 4 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 169352828833825 0 1 5 4 3 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169327059031585 0 1 5 4 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169767309955105 0 1 5 4 3 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_0 G b0_10))
  · exact Or.inr (fast10 150677774159905 0 1 5 4 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))

theorem b910_287 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (b2_9 : G.blue 2 9) (r5_11 : G.red 5 11) (r7_11 : G.red 7 11) (b3_8 : G.blue 3 8) (r1_5 : G.red 1 5) (r0_7 : G.red 0 7) (r3_10 : G.red 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e24 G with r2_8|b2_8
  · exact Or.inl (fast9 148659826091280 1 5 9 8 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
  · rcases e48 G with r6_8|b6_8
    · rcases e33 G with r3_9|b3_9
      · exact Or.inl (fast9 57619538530320 1 5 11 10 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
      · rcases e20 G with r2_4|b2_4
        · exact Or.inl (fast9 148436489102625 0 1 5 4 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 78066136549665 0 1 7 11 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 92361281516145 0 2 3 10 11 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e19 G with r1_11|b1_11
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 444937024065 0 2 3 1 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 113525920925985 0 1 5 9 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 7179474383905 0 1 3 2 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 57608564737825 0 1 11 10 8 9 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_0 G b0_6))
    · rcases e53 G with r7_9|b7_9
      · exact Or.inl (fast9 113525920925985 0 1 5 9 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
      · rcases e3 G with r0_5|b0_5
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 75868855625505 0 1 5 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 92361399415425 0 2 3 10 11 5 4 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_1 G r1_4) r1_7 (r7_0 G r0_7))
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 92360965894785 0 2 3 10 11 6 7 1 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_0 G r0_5))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 92361281516145 0 2 3 10 11 5 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5) r1_7 (r7_6 G) (r6_0 G r0_6))
                · exact Or.inr (fast10 167568317039905 0 1 4 3 2 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 113537465747745 0 1 8 9 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 427226121505 0 1 8 3 2 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_288 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (b2_9 : G.blue 2 9) (r5_11 : G.red 5 11) (r7_11 : G.red 7 11) (b3_8 : G.blue 3 8) (r1_5 : G.red 1 5) (r0_7 : G.red 0 7) (_b3_10 : G.blue 3 10) (r6_8 : G.red 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e26 G with r2_10|b2_10
  · exact Or.inl (fast9 74112216072705 0 2 10 11 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
  · rcases e35 G with r3_11|b3_11
    · exact Or.inl (fast9 70813681201665 0 2 3 11 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
    · rcases e3 G with r0_5|b0_5
      · rcases e33 G with r3_9|b3_9
        · exact Or.inl (fast9 298341905025 0 2 3 9 8 6 7 1 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_0 G r0_5))
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 76311237230625 0 1 5 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 150931428605985 0 1 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e12 G with r1_4|b1_4
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 148732942221345 0 1 5 9 8 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 371636504865 0 1 4 5 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 434671487265 0 1 7 6 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 132667837538560 2 7 6 4 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 298335635745 0 1 5 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 11584936306465 0 1 4 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
      · rcases e19 G with r1_11|b1_11
        · rcases e10 G with r1_2|b1_2
          · rcases e16 G with r1_8|b1_8
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 444937274145 0 1 2 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 74112216072225 0 1 10 11 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                · exact Or.inr (fast10 74174096300065 0 1 10 11 3 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 130030145996065 0 1 8 9 2 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 130038735930145 0 1 2 9 8 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 57616997385505 0 1 11 10 2 9 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) (b5_0 G b0_5))

theorem b910_289 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (b2_9 : G.blue 2 9) (r5_11 : G.red 5 11) (r7_11 : G.red 7 11) (b3_8 : G.blue 3 8) (r1_5 : G.red 1 5) (r0_7 : G.red 0 7) (b3_10 : G.blue 3 10) (b6_8 : G.blue 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e24 G with r2_8|b2_8
  · rcases e30 G with r3_6|b3_6
    · exact Or.inl (fast9 298906056225 0 1 5 9 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
    · rcases e19 G with r1_11|b1_11
      · rcases e40 G with r4_10|b4_10
        · exact Or.inl (fast9 57690007341345 0 1 11 10 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
        · rcases e43 G with r5_7|b5_7
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 95074472954145 0 1 5 7 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 141036260193825 0 1 5 9 8 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 88477456664865 0 1 6 7 11 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                · rcases e3 G with r0_5|b0_5
                  · rcases e2 G with r0_4|b0_4
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 148732841559585 0 1 5 9 8 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 507620443425 0 1 7 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e8 G with r0_10|b0_10
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 70885586241825 0 1 5 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 158628295214625 0 1 5 9 8 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 70811936397345 0 1 7 11 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 53293118130465 0 1 11 7 6 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 7176945248545 0 1 6 5 4 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                            · rcases e29 G with r3_5|b3_5
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 509359441185 0 1 5 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 53293118130465 0 1 11 7 6 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 11583581677345 0 1 6 5 4 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 11583582660385 0 1 6 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 186332911785505 0 1 6 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 150993921275425 0 1 6 8 9 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                  · exact Or.inr (fast10 9238536078625 0 1 6 3 2 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 70884952181025 0 1 7 11 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
            · exact Or.inr (fast10 132668374524160 2 3 6 7 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
      · rcases e2 G with r0_4|b0_4
        · rcases e4 G with r0_6|b0_6
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 148732841559585 0 1 5 9 8 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
            · rcases e3 G with r0_5|b0_5
              · rcases e7 G with r0_9|b0_9
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 298654397985 0 1 5 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 141036260193825 0 1 5 9 8 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 290066924145 0 2 8 9 5 4 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_7 (r7_6 G) (r6_0 G r0_6))
                      · exact Or.inr (fast10 186333985396240 1 4 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 57900588819745 0 1 11 10 2 3 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 57204814734625 0 1 11 10 2 3 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 57608564737825 0 1 11 10 8 9 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 57690152392225 0 1 11 10 3 2 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_0 G b0_4))
  · rcases e14 G with r1_6|b1_6
    · rcases e33 G with r3_9|b3_9
      · exact Or.inl (fast9 88443096959265 0 1 6 7 11 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
      · rcases e2 G with r0_4|b0_4
        · rcases e19 G with r1_11|b1_11
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 123146720588385 0 2 3 6 7 1 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 95040169377825 0 1 6 7 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 88468869414945 0 1 6 7 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                · rcases e46 G with r5_10|b5_10
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 113250780394065 0 2 3 7 1 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 113251115926065 0 2 1 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e3 G with r0_5|b0_5
                        · rcases e7 G with r0_9|b0_9
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 95211966431265 0 1 6 7 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 151351231586560 2 3 7 6 4 5 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9))
                          · exact Or.inr (fast10 151351795401505 0 1 2 3 7 6 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                        · exact Or.inr (fast10 5940085080865 0 1 2 3 10 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 123146468930145 0 2 3 7 6 1 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 149160798265600 2 3 7 6 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
          · rcases e54 G with r7_10|b7_10
            · rcases e3 G with r0_5|b0_5
              · rcases e4 G with r0_6|b0_6
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 113548352028705 0 1 5 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 113252001395265 0 2 3 1 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 128643990849825 0 1 6 7 10 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_5 G r5_10) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 6014085169185 0 1 6 7 10 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 92360707967265 0 1 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 111640216338465 0 1 6 7 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 132286123671585 0 1 6 7 9 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 57700889155105 0 1 11 10 3 2 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) b6_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 57836130629665 0 1 11 10 4 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 186113927357200 1 3 2 9 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 57608564737825 0 1 11 10 8 9 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 57204814730785 0 1 11 10 3 2 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · rcases e6 G with r0_8|b0_8
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 70958600814705 0 4 5 11 7 6 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6) r1_9 (r9_8 G) (r8_0 G r0_8))
                · exact Or.inr (fast10 185970054288400 1 9 8 2 3 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 57218997651745 0 1 11 10 7 6 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_0 G b0_8))
        · rcases e19 G with r1_11|b1_11
          · rcases e54 G with r7_10|b7_10
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 111051805853985 0 1 6 7 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · rcases e27 G with r2_11|b2_11
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 148732036253985 0 1 5 9 8 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 111051806345505 0 1 6 7 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 130332195029025 0 1 5 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 148641926875425 0 1 9 5 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · exact Or.inr (fast10 251665011745 0 1 9 2 3 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e8 G with r0_10|b0_10
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 97858689119265 0 1 3 2 11 5 4 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_7 r7_10 (r10_0 G r0_10))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 151066892055105 0 2 3 1 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 290320966945 0 1 8 9 2 3 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                            · exact Or.inr (fast10 11503335020545 0 4 5 6 7 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 371390559265 0 1 3 2 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 167844724875520 2 3 5 4 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                · rcases e52 G with r7_8|b7_8
                  · rcases e18 G with r1_10|b1_10
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 434923637025 0 1 6 7 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 74111813421345 0 1 10 11 5 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_0 G r0_2))
                        · exact Or.inr (fast10 186333453902080 2 7 6 4 5 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                    · exact Or.inr (fast10 74182826812705 0 1 10 11 2 3 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_0 G b0_4))
                  · exact Or.inr (fast10 185968954343680 2 9 8 7 6 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_2 G b2_11))
            · rcases e16 G with r1_8|b1_8
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 371921531505 0 2 3 5 9 8 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_1 G r1_8) r1_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 151067479244865 0 7 6 1 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 11440051340545 0 4 5 3 2 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 7986643363105 0 1 8 9 2 3 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
          · exact Or.inr (fast10 57690152392225 0 1 11 10 3 2 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_0 G b0_4))
    · rcases e9 G with r0_11|b0_11
      · rcases e41 G with r4_11|b4_11
        · rcases e33 G with r3_9|b3_9
          · exact Or.inl (fast9 70850592475425 0 1 7 11 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
          · rcases e8 G with r0_10|b0_10
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 87962661718305 0 1 5 4 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 150994682314785 0 1 7 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e3 G with r0_5|b0_5
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 150977569554465 0 1 7 6 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e29 G with r3_5|b3_5
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 150635075880225 0 1 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 111051554195745 0 1 7 6 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                          · rcases e59 G with r9_11|b9_11
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 141246714950145 0 2 3 5 4 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 87961810405665 0 1 7 6 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 113252118114945 0 2 3 5 4 11 10 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10) r1_7 (r7_0 G r0_7))
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e6 G with r0_8|b0_8
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 150634976588385 0 2 3 5 4 1 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                        · exact Or.inr (fast10 169696171275280 1 4 3 2 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                                      · exact Or.inr (fast10 74328788334625 0 1 10 11 6 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 76454763849505 0 1 6 11 10 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 150634976588385 0 2 3 5 4 1 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e4 G with r0_6|b0_6
                                    · rcases e6 G with r0_8|b0_8
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 105555419279985 0 2 3 5 4 11 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_1 G r1_11) r1_7 (r7_6 G) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 186188845691920 1 4 3 2 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                                      · exact Or.inr (fast10 149095595590945 0 1 4 3 2 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 151140067132705 0 1 4 3 2 8 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 4916029576720 1 4 5 10 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                              · exact Or.inr (fast10 167844474200320 2 3 4 5 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 88550220890145 0 1 7 6 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 76455525875745 0 1 7 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 111778792218880 2 3 5 4 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e40 G with r4_10|b4_10
                            · rcases e51 G with r6_11|b6_11
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 111052556896545 0 1 5 4 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 94558881253665 0 1 7 6 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 662556792865 0 1 6 7 3 4 5 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e53 G with r7_9|b7_9
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 148709758601505 0 1 7 9 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 150676098541345 0 1 6 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 150634975487265 0 1 5 4 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 150635076125985 0 1 5 4 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e11 G with r1_3|b1_3
                                            · exact Or.inl (fast9 148436491317825 0 2 3 1 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 151021368128545 0 1 3 2 9 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 3962230423585 0 1 10 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 111778792096000 2 4 5 3 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                                  · exact Or.inr (fast10 434925897505 0 1 6 7 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e57 G with r8_11|b8_11
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 115747341729825 0 1 5 9 8 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 6160107599905 0 1 6 7 10 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 111770235838720 2 3 5 4 10 11 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_2 G b2_9))
                              · exact Or.inr (fast10 76527778035745 0 1 6 11 10 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 57701140813345 0 1 11 10 3 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 434926880545 0 1 6 7 8 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
            · rcases e29 G with r3_5|b3_5
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 70803348556065 0 1 7 11 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 169840237368865 0 1 6 4 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 11583582660385 0 1 6 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
        · rcases e6 G with r0_8|b0_8
          · rcases e53 G with r7_9|b7_9
            · rcases e8 G with r0_10|b0_10
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 589827158625 0 2 3 6 7 1 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e2 G with r0_4|b0_4
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 76456695693345 0 1 5 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 111640967249985 0 4 5 1 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 590393394465 0 1 5 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 151068767957505 0 2 3 5 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 169694199297040 1 6 3 2 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                            · exact Or.inr (fast10 148459900982305 0 1 6 2 3 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 169612594930960 1 6 8 9 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 167568200058145 0 1 6 3 2 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
              · exact Or.inr (fast10 169685618816545 0 1 6 8 9 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e29 G with r3_5|b3_5
              · rcases e18 G with r1_10|b1_10
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 73668729276705 0 1 10 11 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 93061614280960 2 3 8 10 11 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_2 G b2_9))
                · exact Or.inr (fast10 169621982836240 1 6 7 9 8 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_1 G b1_10))
              · exact Or.inr (fast10 95277813080320 2 3 5 4 11 10 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_2 G b2_9))
          · exact Or.inr (fast10 95219475576865 0 1 6 4 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 186332911785505 0 1 6 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
end WildCycles.Offset
