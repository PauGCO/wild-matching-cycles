import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_644 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b0_7 : G.blue 0 7) (b1_6 : G.blue 1 6) (b5_9 : G.blue 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · rcases e34 G with r3_10|b3_10
    · rcases e37 G with r4_7|b4_7
      · exact Or.inl (fast9 95147486572560 1 5 4 7 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_1 G r1_8))
      · rcases e24 G with r2_8|b2_8
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 129757555479585 0 1 8 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
          · rcases e58 G with r9_10|b9_10
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 94597780895760 1 5 6 7 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_1 G r1_8))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 76317276207120 1 5 4 11 10 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_1 G r1_8))
                · rcases e31 G with r3_7|b3_7
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 131981662966800 1 5 4 2 3 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 150656549663760 1 5 3 2 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e35 G with r3_11|b3_11
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 111063568315425 0 1 8 2 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 150929448072720 1 5 4 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 92949117415440 1 5 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 8350862426145 0 1 5 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 115665482564880 1 8 9 3 2 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_1 G r1_10))
                                        · rcases e40 G with r4_10|b4_10
                                          · exact Or.inl (fast9 4438398040080 1 5 4 10 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_1 G r1_8))
                                          · exact Or.inr (fast10 167486601759265 0 1 6 8 9 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                    · rcases e32 G with r3_8|b3_8
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 113839452667920 1 5 4 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                                        · exact Or.inr (fast10 186259986461185 0 2 3 4 5 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 516526807585 0 1 6 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 176282694817825 0 1 6 8 9 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 186178299430945 0 1 6 8 9 5 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 113839453519905 0 1 5 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 74330440794145 0 1 10 11 4 7 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 150656549663760 1 5 3 2 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                      · exact Or.inr (fast10 73669550643745 0 1 10 11 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 362981857825 0 1 6 8 9 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · rcases e27 G with r2_11|b2_11
              · rcases e30 G with r3_6|b3_6
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 95146412831760 1 5 4 2 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_1 G r1_8))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150660745020705 0 1 5 3 2 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 70409666127120 1 5 4 11 2 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_1 G r1_8))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e48 G with r6_8|b6_8
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 92397767980560 1 5 4 10 11 2 3 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 r6_8 (r8_1 G r1_8))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 106207833507105 0 1 5 3 2 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 105593787401505 0 1 5 3 2 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 150656549663760 1 5 3 2 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                                    · exact Or.inr (fast10 111712695418945 0 7 6 1 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 131981746847760 1 5 4 3 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                              · exact Or.inr (fast10 130103200225825 0 1 6 8 9 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 186397336298785 0 1 6 4 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 73707378735120 1 5 10 11 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_1 G r1_8))
                      · exact Or.inr (fast10 8131506145825 0 1 6 7 8 9 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                · exact Or.inr (fast10 186368637940225 0 2 3 6 7 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 167607934454305 0 1 6 7 4 5 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
        · rcases e30 G with r3_6|b3_6
          · rcases e26 G with r2_10|b2_10
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 113839519576080 1 5 3 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
              · rcases e47 G with r5_11|b5_11
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 131981746847760 1 5 4 3 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                  · exact Or.inr (fast10 186397336294945 0 1 6 4 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 113838164019745 0 1 6 4 5 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
            · exact Or.inr (fast10 186259902564385 0 1 6 4 5 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 509549823265 0 1 6 3 2 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_0 G b0_7))
    · rcases e25 G with r2_9|b2_9
      · rcases e59 G with r9_11|b9_11
        · rcases e37 G with r4_7|b4_7
          · exact Or.inl (fast9 113903878283520 2 3 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
          · rcases e32 G with r3_8|b3_8
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 123559920813345 0 1 5 3 2 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 r9_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · rcases e24 G with r2_8|b2_8
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 92809950627600 1 5 4 10 11 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_8 (r8_1 G r1_8))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151139902309665 0 1 5 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 132392370062625 0 1 5 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 123735409439760 1 5 3 2 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                          · exact Or.inr (fast10 7258553930785 0 1 6 2 3 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 9156927396385 0 1 6 8 9 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 186186870261505 0 6 4 5 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186259902595105 0 1 6 4 5 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 132353768069665 0 1 6 4 5 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 186229837825825 0 1 6 4 5 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e40 G with r4_10|b4_10
    · rcases e31 G with r3_7|b3_7
      · rcases e26 G with r2_10|b2_10
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 129744673719585 0 1 5 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
          · rcases e28 G with r3_4|b3_4
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 113903878029345 0 1 5 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 131981664079905 0 1 5 4 3 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e23 G with r2_7|b2_7
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 5723454316800 2 3 9 8 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 148805856149760 2 4 5 3 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 128197880647680 3 5 4 10 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 146744271970560 2 3 5 4 10 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_2 G r2_7))
                              · exact Or.inr (fast10 94845889219105 0 1 8 9 11 10 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                            · exact Or.inr (fast10 290603829025 0 1 8 9 5 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 111052556900385 0 1 5 4 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                            · exact Or.inr (fast10 445222495105 0 3 2 4 5 9 8 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8) b1_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 149159969842465 0 1 6 4 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e11 G with r1_3|b1_3
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 8066830966800 1 3 7 6 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 129764729298960 1 3 7 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 95137824018465 0 1 5 4 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                            · exact Or.inr (fast10 290033412385 0 1 8 9 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 662876664865 0 1 3 2 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e24 G with r2_8|b2_8
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 131981748936960 2 3 4 5 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 10337989711905 0 1 5 4 3 9 8 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 169759177441345 0 7 6 1 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 176429799638305 0 1 6 7 2 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 132229163817505 0 1 8 9 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 445222498945 0 2 3 4 5 9 8 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8) b1_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e57 G with r8_11|b8_11
          · rcases e24 G with r2_8|b2_8
            · rcases e28 G with r3_4|b3_4
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 123173373756705 0 1 5 3 2 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 128670932148480 2 3 5 4 10 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                  · exact Or.inr (fast10 186105350981665 0 1 8 9 5 4 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) b2_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186105233569825 0 1 8 9 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186259902564385 0 1 6 4 5 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 151075530476065 0 1 6 4 5 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
      · exact Or.inr (fast10 290033408545 0 1 8 9 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 186251851857985 0 7 6 1 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_645 (_b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r1_8 : G.red 1 8) (r4_11 : G.red 4 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · exact Or.inl (fast9 150920862584865 0 1 8 9 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
  · rcases e10 G with r1_2|b1_2
    · exact Or.inl (fast9 130038734795280 1 2 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
    · rcases e24 G with r2_8|b2_8
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 92990344691745 0 1 8 10 11 4 5 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_0 G r0_9))
        · rcases e31 G with r3_7|b3_7
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 70409095706640 1 5 4 11 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_1 G r1_8))
            · rcases e34 G with r3_10|b3_10
              · rcases e44 G with r5_8|b5_8
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 94560301903905 0 1 5 4 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 148459843306785 0 1 5 3 2 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 113265003036705 0 1 8 5 4 11 10 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_0 G r0_7))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 131980894552080 1 6 7 3 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 111090210382080 2 3 7 6 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_2 G r2_8))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 76375660892160 3 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7))
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 92374167855360 2 3 8 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 94588068206625 0 1 5 4 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 75894490367760 1 5 4 11 10 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_1 G r1_7))
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 75906972606480 1 5 4 11 10 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) r6_8 (r8_1 G r1_8))
                                          · rcases e25 G with r2_9|b2_9
                                            · exact Or.inl (fast9 76454715156240 1 5 4 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                                            · exact Or.inr (fast10 76447028914465 0 1 7 11 10 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 169760847315745 0 1 2 3 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 76317276207120 1 5 4 11 10 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_1 G r1_8))
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 75906972606480 1 5 4 11 10 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) r6_8 (r8_1 G r1_8))
                                    · exact Or.inr (fast10 130105357238305 0 1 6 8 9 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 184054783689505 0 1 2 3 8 9 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 76454715160080 1 5 4 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                          · exact Or.inr (fast10 93047909516065 0 1 2 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 76454715156240 1 5 4 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                  · exact Or.inr (fast10 176220770075425 0 1 2 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
              · rcases e39 G with r4_9|b4_9
                · rcases e48 G with r6_8|b6_8
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 111686925619200 3 7 6 8 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_3 G r3_9))
                    · exact Or.inr (fast10 111737996591905 0 1 2 3 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 111778537161505 0 1 2 3 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 111739883045665 0 1 2 3 10 11 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_0 G b0_9))
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 76317276207120 1 5 4 11 10 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_1 G r1_8))
            · rcases e44 G with r5_8|b5_8
              · rcases e48 G with r6_8|b6_8
                · rcases e39 G with r4_9|b4_9
                  · rcases e46 G with r5_10|b5_10
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 315548194320 1 5 4 9 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_1 G r1_8))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 94588068206625 0 1 5 4 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 94598671376640 2 3 5 4 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_2 G r2_8))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 148459843306785 0 1 5 3 2 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 129987324944640 2 3 9 4 5 10 11 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_2 G r2_8))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 75906976784640 2 3 4 11 10 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) r6_8 (r8_2 G r2_8))
                                    · exact Or.inr (fast10 151322267829025 0 1 2 3 4 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 169326273839905 0 1 2 3 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 151322272006945 0 1 2 5 4 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                    · exact Or.inr (fast10 10584251122465 0 1 2 3 7 6 4 5 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_0 G b0_9))
                  · exact Or.inr (fast10 186368664224545 0 1 2 3 7 6 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186398728536865 0 1 2 3 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 727301178145 0 1 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e45 G with r5_9|b5_9
        · rcases e39 G with r4_9|b4_9
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 95137824018465 0 1 5 4 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
            · rcases e53 G with r7_9|b7_9
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 92855196844065 0 1 8 10 11 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                · rcases e46 G with r5_10|b5_10
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 92842315096320 2 3 5 10 11 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 95140239900705 0 1 5 4 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 76375409229840 1 5 4 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 74294350939920 1 8 10 11 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_1 G r1_9))
                            · exact Or.inr (fast10 169687832863585 0 3 2 8 9 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 92990344691745 0 1 8 10 11 4 5 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 169477385094145 0 9 8 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e31 G with r3_7|b3_7
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 76375660892160 3 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7))
                      · exact Or.inr (fast10 186178351858465 0 1 2 8 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185818916799265 0 1 2 3 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e46 G with r5_10|b5_10
                · rcases e3 G with r0_5|b0_5
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 123433075103265 0 1 8 9 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 76373118124065 0 1 4 11 10 8 9 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_5 (r5_0 G r0_5))
                      · exact Or.inr (fast10 169768581793825 0 1 4 6 7 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) b2_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 111639087494160 1 5 3 2 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_1 G r1_8))
                    · exact Or.inr (fast10 186261258307585 0 5 4 6 7 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 11357631546145 0 1 2 8 9 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 169687833248545 0 1 2 8 9 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 176285194584865 0 1 2 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))

theorem b910_646 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r1_8 : G.red 1 8) (b4_11 : G.blue 4 11) (r5_9 : G.red 5 9) (r2_11 : G.red 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · exact Or.inl (fast9 150920861083425 0 1 8 9 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
  · rcases e2 G with r0_4|b0_4
    · exact Or.inl (fast9 92371870643745 0 1 8 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
    · rcases e17 G with r1_9|b1_9
      · rcases e51 G with r6_11|b6_11
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 123422733522465 0 1 5 9 3 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 106172751513360 1 5 4 7 6 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_1 G r1_9))
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 130041277067280 1 5 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 148803591094305 0 1 5 3 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                · rcases e11 G with r1_3|b1_3
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 70958856545040 1 3 2 11 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_1 G r1_8))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 113903690326800 1 3 2 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 76510556267280 1 3 2 11 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_1 G r1_9))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 113902535853345 0 1 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e34 G with r3_10|b3_10
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 113902536107280 1 3 5 4 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                  · rcases e32 G with r3_8|b3_8
                                    · rcases e46 G with r5_10|b5_10
                                      · rcases e52 G with r7_8|b7_8
                                        · exact Or.inl (fast9 70950268707600 1 3 2 11 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 113902535001360 1 5 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                          · rcases e22 G with r2_6|b2_6
                                            · exact Or.inl (fast9 95146484966160 1 3 2 6 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_1 G r1_8))
                                            · exact Or.inr (fast10 169477379741185 0 9 8 4 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 95138702434320 1 3 7 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                                        · exact Or.inr (fast10 95284931080705 0 2 3 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 169477269767425 0 9 8 3 2 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 130469027402785 0 1 7 2 3 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 113902535853345 0 1 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e42 G with r5_6|b5_6
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 92947495265040 1 3 2 10 11 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_1 G r1_8))
                                  · exact Or.inr (fast10 185818375616545 0 1 7 5 4 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 726763328545 0 1 7 2 3 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 113902535001360 1 5 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 70950268707600 1 3 2 11 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                          · exact Or.inr (fast10 130103955200545 0 1 7 8 9 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e21 G with r2_5|b2_5
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 113903692415760 1 5 2 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 132254930261520 1 5 4 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 88615747073040 1 5 3 2 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                            · exact Or.inr (fast10 169832939533345 0 1 3 2 7 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169327061251105 0 1 3 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169326241395265 0 2 3 1 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 132254930261520 1 5 4 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
          · rcases e31 G with r3_7|b3_7
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 131981176231440 1 5 6 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
              · rcases e32 G with r3_8|b3_8
                · rcases e24 G with r2_8|b2_8
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 298654397985 0 1 5 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 93011814086160 1 5 4 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 111276430755600 1 5 9 8 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_1 G r1_7))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 113902535001360 1 5 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 132254931113505 0 1 5 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 74296357578000 1 8 10 11 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_1 G r1_9))
                              · exact Or.inr (fast10 76528674537505 0 1 7 11 10 4 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 169614825030145 0 2 8 9 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 176285195579905 0 2 3 8 9 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
            · rcases e48 G with r6_8|b6_8
              · rcases e10 G with r1_2|b1_2
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 654567617040 1 2 3 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 57755877507600 1 2 11 10 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 132254931113505 0 1 5 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 95210954568720 1 5 3 2 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_1 G r1_9))
                        · exact Or.inr (fast10 130404955206145 0 2 3 7 6 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 132254931113505 0 1 5 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                  · exact Or.inr (fast10 123808170656545 0 1 2 3 7 6 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_4 G b4_11) b4_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 169832754983425 0 2 3 7 6 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e48 G with r6_8|b6_8
        · rcases e31 G with r3_7|b3_7
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 131981126096400 1 5 4 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
            · rcases e44 G with r5_8|b5_8
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 113284211557665 0 1 5 3 2 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_0 G r0_6))
                · rcases e21 G with r2_5|b2_5
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 444934935585 0 1 5 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 167350802346240 2 5 9 8 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 132254930261520 1 5 4 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                        · exact Or.inr (fast10 132149248563745 0 1 9 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 167629157310720 2 3 7 6 8 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_5 G r5_8) r5_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                    · exact Or.inr (fast10 92566873180705 0 1 9 10 11 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
              · exact Or.inr (fast10 169550399537185 0 1 9 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e44 G with r5_8|b5_8
            · rcases e58 G with r9_10|b9_10
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 94598670070800 1 5 3 2 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_1 G r1_8))
                · rcases e38 G with r4_8|b4_8
                  · rcases e21 G with r2_5|b2_5
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 95137823757345 0 1 5 2 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 167157278449920 2 3 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_2 G r2_11))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 167624577450240 2 7 6 8 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 113902535853345 0 1 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 444934935585 0 1 5 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e42 G with r5_6|b5_6
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 167569561493760 2 3 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                                      · rcases e52 G with r7_8|b7_8
                                        · exact Or.inl (fast9 167633986003200 2 3 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 113838110491920 1 5 4 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                                          · exact Or.inr (fast10 169549471708705 0 1 9 8 7 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 150993872578320 1 5 4 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
                                      · exact Or.inr (fast10 73669550647585 0 1 10 11 4 5 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 169550008575265 0 1 9 8 2 3 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_4 G b4_7) b4_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169550008571425 0 1 9 8 3 2 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_4 G b4_7) b4_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 95073549169680 1 5 3 2 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_1 G r1_6))
                      · exact Or.inr (fast10 185819668444705 0 1 6 4 5 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 113475183811105 0 1 9 8 4 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 92567400520225 0 1 9 10 11 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 225608899105 0 1 9 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · rcases e43 G with r5_7|b5_7
          · rcases e31 G with r3_7|b3_7
            · rcases e28 G with r3_4|b3_4
              · rcases e46 G with r5_10|b5_10
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 4834139861025 0 1 5 10 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 131981495189520 1 5 4 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 167568993173760 2 6 7 3 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_3 G r3_7) r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 167569226092800 2 4 5 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 113290502161680 1 5 4 3 2 11 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_1 G r1_8))
                            · exact Or.inr (fast10 148659103140385 0 1 9 8 6 7 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_0 G b0_2))
                          · exact Or.inr (fast10 169549572343585 0 1 9 8 7 6 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 134365461348385 0 1 9 8 6 7 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 123370335672865 0 1 9 8 6 7 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · rcases e20 G with r2_4|b2_4
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 95146412831760 1 5 4 2 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_1 G r1_8))
                · exact Or.inr (fast10 132164817951265 0 1 9 8 6 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 176146893862945 0 1 9 8 6 7 3 2 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 169550368079905 0 1 9 8 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_647 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r1_8 : G.red 1 8) (b4_11 : G.blue 4 11) (r5_9 : G.red 5 9) (b2_11 : G.blue 2 11) (r6_11 : G.red 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e23 G with r2_7|b2_7
  · exact Or.inl (fast9 131981494989840 1 5 3 2 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
  · rcases e17 G with r1_9|b1_9
    · rcases e37 G with r4_7|b4_7
      · exact Or.inl (fast9 113903692611600 1 5 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
      · rcases e5 G with r0_7|b0_7
        · exact Or.inl (fast9 130041278103585 0 1 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
        · rcases e11 G with r1_3|b1_3
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 95137897128720 1 3 2 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 113903693471760 1 3 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
              · rcases e34 G with r3_10|b3_10
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 130041278111760 1 3 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 148803592138785 0 1 3 5 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e46 G with r5_10|b5_10
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 93013794627600 1 3 5 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 76454769926160 1 3 6 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_8 G) (r8_1 G r1_8))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 130038862221345 0 1 5 9 8 10 11 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_0 G r0_3))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 76454770909200 1 3 6 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8))
                                · exact Or.inr (fast10 148795652745505 0 1 7 8 9 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 113902618886160 1 5 4 3 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                          · exact Or.inr (fast10 185818346382625 0 1 7 6 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e7 G with r0_9|b0_9
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 6141812093985 0 1 3 2 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 130360984749345 0 1 5 3 2 10 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 507750226465 0 1 7 5 4 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 93003230683920 1 3 2 10 11 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_1 G r1_9))
                              · exact Or.inr (fast10 141464753877505 0 2 3 6 7 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 123872024745505 0 1 7 6 3 2 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 185818375616545 0 1 7 5 4 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 130041278111760 1 3 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                  · exact Or.inr (fast10 185818375620385 0 1 7 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e46 G with r5_10|b5_10
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 113902618686480 1 5 3 2 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
              · rcases e38 G with r4_8|b4_8
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 111688596783120 1 5 4 8 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_1 G r1_9))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 148459993711905 0 1 5 3 2 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 113903692427280 1 5 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 94597534973985 0 1 7 6 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_0 G r0_8))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 113839268954145 0 1 5 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 5948533143585 0 1 5 4 10 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 185819167470625 0 1 3 2 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 88624620516385 0 1 3 2 11 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_4 G b4_11) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 111297756668160 2 3 9 5 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_2 G r2_8))
                            · exact Or.inr (fast10 186398980191265 0 1 3 2 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 655611016225 0 1 3 2 6 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                    · exact Or.inr (fast10 176357666010145 0 1 3 2 8 9 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_0 G b0_11))
                · rcases e53 G with r7_9|b7_9
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 132230610419745 0 1 8 9 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 111671416730640 1 5 3 2 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_1 G r1_9))
                        · exact Or.inr (fast10 111052698760225 0 1 3 2 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 186397369971745 0 1 3 2 6 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 176438951621665 0 1 3 2 6 7 9 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 185818916795425 0 1 3 2 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e34 G with r3_10|b3_10
      · rcases e44 G with r5_8|b5_8
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 130019803287585 0 1 5 9 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
          · rcases e38 G with r4_8|b4_8
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 148803591094305 0 1 5 3 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 130041277067280 1 5 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                · rcases e24 G with r2_8|b2_8
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 94597529237520 1 5 7 6 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_1 G r1_8))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 113289512321040 1 5 4 7 6 11 10 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_1 G r1_8))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 150793738260480 3 9 5 4 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 92397734426640 1 5 4 10 11 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_1 G r1_8))
                              · exact Or.inr (fast10 224821484065 0 1 9 8 7 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 167350454651425 0 1 9 8 7 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                      · exact Or.inr (fast10 225394120225 0 1 9 8 3 2 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 95147285049360 1 5 7 6 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_1 G r1_8))
                    · exact Or.inr (fast10 105779047105825 0 1 9 8 2 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
            · rcases e26 G with r2_10|b2_10
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 76454765295120 1 5 6 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                · exact Or.inr (fast10 176147470289185 0 1 9 8 4 5 6 7 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 186042783434785 0 1 9 8 4 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 176147469306145 0 1 9 8 5 4 6 7 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_0 G b0_11))
      · rcases e44 G with r5_8|b5_8
        · rcases e53 G with r7_9|b7_9
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 111688596787200 3 5 4 8 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_3 G r3_9))
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150978421604385 0 1 5 3 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
              · exact Or.inr (fast10 11220434655265 0 1 9 8 4 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 132148711823905 0 1 9 7 6 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 176147469306145 0 1 9 8 5 4 6 7 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_0 G b0_11))

theorem b910_648 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r1_8 : G.red 1 8) (b4_11 : G.blue 4 11) (r5_9 : G.red 5 9) (b2_11 : G.blue 2 11) (_b6_11 : G.blue 6 11) (r1_10 : G.red 1 10) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · exact Or.inl (fast9 290066556705 0 1 8 9 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
  · rcases e50 G with r6_10|b6_10
    · exact Or.inl (fast9 10112370497040 1 8 9 5 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_1 G r1_10))
    · rcases e5 G with r0_7|b0_7
      · exact Or.inl (fast9 3661734377505 0 1 10 8 9 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 10411845899280 1 6 7 2 3 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_1 G r1_10))
        · rcases e43 G with r5_7|b5_7
          · rcases e39 G with r4_9|b4_9
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 150849187771920 1 8 9 5 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 10412080112400 1 3 2 7 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 3661469083425 0 1 10 8 9 3 2 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_0 G r0_5))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 10112506029840 1 8 9 4 5 3 2 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_10 (r10_1 G r1_10))
                    · exact Or.inr (fast10 94560024343585 0 1 3 2 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · rcases e32 G with r3_8|b3_8
              · rcases e6 G with r0_8|b0_8
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 3888291804705 0 1 10 5 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 315549046305 0 1 5 9 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                    · exact Or.inr (fast10 167486602742305 0 1 6 8 9 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 150849187771920 1 8 9 5 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 10412126922000 1 5 6 7 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                    · exact Or.inr (fast10 71031619858945 0 2 3 11 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 88477450803745 0 1 6 7 11 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · rcases e28 G with r3_4|b3_4
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 10412613649680 1 5 4 3 2 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_9 (r9_8 G) r8_10 (r10_1 G r1_10))
              · rcases e32 G with r3_8|b3_8
                · rcases e6 G with r0_8|b0_8
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 40671401505 0 1 5 4 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 3886950934305 0 1 10 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 9178351878945 0 1 2 3 9 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                          · exact Or.inr (fast10 176220201878305 0 1 2 9 8 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 186179911155745 0 1 6 8 9 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 93022607245345 0 1 6 10 11 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 517062564385 0 1 6 4 5 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 92361721411105 0 1 6 10 11 2 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_0 G b0_7))

theorem b910_649 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (_b7_11 : G.blue 7 11) (r1_8 : G.red 1 8) (_b4_11 : G.blue 4 11) (r5_9 : G.red 5 9) (b2_11 : G.blue 2 11) (b6_11 : G.blue 6 11) (r1_10 : G.red 1 10) (b2_7 : G.blue 2 7) (r0_9 : G.red 0 9) (r2_6 : G.red 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · exact Or.inl (fast9 5030849578785 0 1 8 10 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_0 G r0_9))
  · rcases e37 G with r4_7|b4_7
    · exact Or.inl (fast9 619921573665 0 1 5 4 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_0 G r0_9))
    · rcases e44 G with r5_8|b5_8
      · rcases e5 G with r0_7|b0_7
        · exact Or.inl (fast9 363330561825 0 1 5 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 654817903905 0 1 5 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e46 G with r5_10|b5_10
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 653714810145 0 1 7 6 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e34 G with r3_10|b3_10
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 5018789893665 0 1 5 10 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 632807261985 0 1 8 5 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_0 G r0_9))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 8349419857185 0 1 5 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 8349486703905 0 1 5 6 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 3951374460705 0 1 10 5 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 149065434488865 0 1 8 5 4 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                              · exact Or.inr (fast10 176575573526305 0 1 7 6 5 4 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 92359890606625 0 1 7 10 11 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · rcases e47 G with r5_11|b5_11
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 74285860292385 0 1 10 11 5 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 131942306847265 0 1 7 4 5 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 131942274406945 0 1 7 6 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · rcases e28 G with r3_4|b3_4
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 3934195709985 0 1 10 8 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 186042255081985 0 2 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e17 G with r1_9|b1_9
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 653714810145 0 1 7 6 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 94558880307745 0 1 7 6 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 167350455634465 0 1 9 8 7 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
      · rcases e17 G with r1_9|b1_9
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 10411594241040 1 7 6 2 3 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_1 G r1_10))
          · rcases e59 G with r9_11|b9_11
            · rcases e32 G with r3_8|b3_8
              · rcases e25 G with r2_9|b2_9
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 436344997665 0 1 5 3 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 92784187502625 0 1 8 10 11 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 3936454989345 0 1 10 8 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 149078318272545 0 1 5 4 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                        · exact Or.inr (fast10 176219025279265 0 1 7 9 8 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 176502560065825 0 1 7 6 4 5 8 9 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 175952804284705 0 1 7 6 4 5 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 158910374021665 0 1 7 6 4 5 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_0 G b0_2))
        · exact Or.inr (fast10 176147469306145 0 1 9 8 5 4 6 7 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_0 G b0_11))

theorem b910_650 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r1_8 : G.red 1 8) (b4_11 : G.blue 4 11) (r5_9 : G.red 5 9) (b2_11 : G.blue 2 11) (b6_11 : G.blue 6 11) (r1_10 : G.red 1 10) (b2_7 : G.blue 2 7) (r0_9 : G.red 0 9) (b2_6 : G.blue 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e35 G with r3_11|b3_11
    · exact Or.inl (fast9 130382325645345 0 1 5 4 8 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_0 G r0_9))
    · rcases e26 G with r2_10|b2_10
      · exact Or.inl (fast9 7237023336225 0 1 5 4 8 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
      · rcases e15 G with r1_7|b1_7
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 653714214945 0 1 7 6 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 6142684495905 0 1 7 6 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
            · rcases e43 G with r5_7|b5_7
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 653645010465 0 1 7 5 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 640830308385 0 1 7 6 8 4 5 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_0 G r0_9))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 149079124672545 0 1 7 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 298658968080 1 2 3 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_1 G r1_6))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 516526006305 0 1 6 7 5 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                            · rcases e44 G with r5_8|b5_8
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 113903662006305 0 1 6 7 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 141244388492065 0 1 2 3 6 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 176574787109665 0 1 2 3 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 3934196696865 0 1 10 8 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e40 G with r4_10|b4_10
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 8350227382305 0 1 7 3 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 4987268984865 0 1 7 10 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 185819668444705 0 1 6 4 5 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 113610535209505 0 1 6 8 9 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                              · exact Or.inr (fast10 141398970418465 0 1 6 3 2 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 176574753555745 0 1 6 3 2 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e47 G with r5_11|b5_11
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 74182680993825 0 1 10 11 5 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                          · exact Or.inr (fast10 167349190289185 0 1 9 8 6 3 2 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                        · exact Or.inr (fast10 176145292617505 0 1 9 8 6 3 2 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 176145355409185 0 1 9 8 5 4 2 3 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 b6_11 (b11_0 G b0_11))
              · rcases e12 G with r1_4|b1_4
                · rcases e24 G with r2_8|b2_8
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 9444637496865 0 1 4 5 3 2 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 640830961185 0 1 7 6 8 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 130105893986560 2 3 6 8 9 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_2 G b2_7))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57814562537505 0 1 11 10 8 4 5 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_0 G r0_9))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e1 G with r0_3|b0_3
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 370248486945 0 1 7 6 9 8 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                            · exact Or.inr (fast10 53366702213665 0 1 11 4 5 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                          · exact Or.inr (fast10 61574384757025 0 1 11 4 5 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 53366384691745 0 1 11 6 7 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                    · exact Or.inr (fast10 176147187434785 0 1 9 8 2 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 185818945910305 0 1 4 5 7 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e34 G with r3_10|b3_10
          · rcases e46 G with r5_10|b5_10
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 8349419857185 0 1 5 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 3942788842785 0 1 10 3 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 149065435471905 0 1 8 4 5 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 113881063391265 0 1 8 4 5 11 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 123734591867425 0 1 7 6 4 5 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                    · exact Or.inr (fast10 176575575622945 0 1 7 6 2 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 183619320911905 0 1 7 6 4 5 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
          · rcases e46 G with r5_10|b5_10
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 3934196696865 0 1 10 8 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 185818344163105 0 1 7 6 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 183619323258145 0 1 7 6 2 3 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_0 G b0_11))
  · rcases e17 G with r1_9|b1_9
    · rcases e15 G with r1_7|b1_7
      · rcases e30 G with r3_6|b3_6
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (fast9 619356575265 0 1 7 6 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 57610948603920 1 5 11 10 8 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_1 G r1_7))
            · rcases e53 G with r7_9|b7_9
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 3919280627745 0 1 10 4 5 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 8350288860705 0 1 7 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 113903405125665 0 1 7 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 3661049659425 0 1 10 8 9 7 6 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) r3_5 (r5_0 G r0_5))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 132392954119440 1 7 6 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 92786728661025 0 1 8 10 11 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 141101103281665 0 5 4 8 9 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 167569560449040 1 5 3 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 8351114084385 0 1 5 3 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 61574641960225 0 1 11 3 2 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 131943100920865 0 1 3 2 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 8350295150625 0 1 7 6 3 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · exact Or.inr (fast10 186187965202945 0 2 6 7 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e12 G with r1_4|b1_4
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 8068502011920 1 4 5 3 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
            · rcases e25 G with r2_9|b2_9
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 113902537101345 0 1 4 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e3 G with r0_5|b0_5
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 92990343247905 0 1 8 10 11 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 4832652986145 0 1 7 10 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 4831847876385 0 1 4 10 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 9315788477985 0 1 4 5 3 2 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · exact Or.inr (fast10 181862934257920 2 3 6 7 10 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_2 G b2_11))
                          · exact Or.inr (fast10 129786740027905 0 2 3 6 7 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_0 G b0_8))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57608405813025 0 1 11 10 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
                        · exact Or.inr (fast10 53283503053345 0 1 11 5 4 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 132392370193680 1 4 5 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                    · exact Or.inr (fast10 106069932716545 0 2 3 6 7 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
              · rcases e43 G with r5_7|b5_7
                · rcases e14 G with r1_6|b1_6
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 113902537101345 0 1 4 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 8349420836385 0 1 4 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 8349422933025 0 1 4 2 3 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 113903407202385 0 5 7 6 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_7 (r7_6 G) (r6_1 G r1_6) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 8350010245185 0 7 6 1 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 53221775656225 0 1 11 3 2 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 176285190157825 0 5 4 8 9 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 95284981408000 2 3 6 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 95137825001505 0 1 4 5 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                      · exact Or.inr (fast10 88541875317025 0 1 6 7 11 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 176364302386465 0 1 6 3 2 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 186042823279105 0 2 9 8 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e58 G with r9_10|b9_10
            · rcases e25 G with r2_9|b2_9
              · rcases e59 G with r9_11|b9_11
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 8068500829200 1 5 3 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 290068653345 0 1 8 9 2 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 9444636517665 0 1 5 4 2 3 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 645405898785 0 1 5 7 6 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 111544604639265 0 1 8 3 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 8350227259425 0 1 7 4 5 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 149078318272545 0 1 5 4 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 149078318011425 0 1 5 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                          · rcases e8 G with r0_10|b0_10
                                            · exact Or.inl (fast9 10309082318625 0 1 5 7 6 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                                            · exact Or.inr (fast10 169327060018465 0 1 4 5 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 111052725655585 0 1 4 5 10 11 7 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_6 (b6_0 G b0_6))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 8350225946145 0 1 7 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 186178343237665 0 1 4 8 9 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 185836339693345 0 1 4 8 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 185836658447905 0 1 4 8 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185818945910305 0 1 4 5 7 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 105915907021345 0 1 4 8 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 176285188060705 0 1 4 8 9 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 130103283784225 0 1 4 8 9 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
      · rcases e25 G with r2_9|b2_9
        · rcases e59 G with r9_11|b9_11
          · rcases e32 G with r3_8|b3_8
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 92784187502625 0 1 8 10 11 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 3934198912545 0 1 10 8 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e58 G with r9_10|b9_10
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 6141806671905 0 1 5 4 10 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 633379110945 0 1 8 3 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 3782125573665 0 1 10 5 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 149078318272545 0 1 5 4 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 132392370062625 0 1 5 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 93003225004065 0 1 5 10 11 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 167169589994785 0 1 7 6 2 3 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 113911995565345 0 1 7 6 2 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_0 G b0_8))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 4757078963745 0 1 8 10 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 149078318007585 0 1 5 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                · exact Or.inr (fast10 185844116161825 0 1 7 6 2 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 185818379932705 0 1 7 2 3 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 167496007485985 0 1 7 6 9 8 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                  · exact Or.inr (fast10 186398158488865 0 1 7 6 2 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 5029413353505 0 1 8 10 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 185848402830625 0 1 7 6 2 3 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_4 G b4_8) b4_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e28 G with r3_4|b3_4
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 3659322127905 0 1 10 8 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
              · exact Or.inr (fast10 106069395834145 0 1 7 6 2 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 176575568373025 0 1 7 6 2 3 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_8 (b8_9 G) b9_11 (b11_0 G b0_11))
        · rcases e47 G with r5_11|b5_11
          · rcases e1 G with r0_3|b0_3
            · rcases e40 G with r4_10|b4_10
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 8349419980065 0 1 5 3 2 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 6141806675745 0 1 5 4 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 4413202993185 0 1 8 10 4 5 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 7984349878305 0 1 8 9 5 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                        · exact Or.inr (fast10 186325143980065 0 1 7 6 4 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 176502559082785 0 1 7 6 5 4 8 9 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 186260719666465 0 1 7 6 2 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 88541623658785 0 1 7 6 11 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_4 G b4_11) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 176365124453665 0 1 7 6 2 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
    · rcases e35 G with r3_11|b3_11
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 113902535857185 0 1 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · exact Or.inr (fast10 176147755501345 0 1 9 8 4 5 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 176147178821665 0 1 9 8 4 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))

theorem b910_651 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r1_8 : G.red 1 8) (b4_11 : G.blue 4 11) (r5_9 : G.red 5 9) (b2_11 : G.blue 2 11) (b6_11 : G.blue 6 11) (r1_10 : G.red 1 10) (b2_7 : G.blue 2 7) (b0_9 : G.blue 0 9) (r5_8 : G.red 5 8) (r7_8 : G.red 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e5 G with r0_7|b0_7
    · exact Or.inl (fast9 363330561825 0 1 5 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
    · rcases e46 G with r5_10|b5_10
      · rcases e4 G with r0_6|b0_6
        · exact Or.inl (fast9 4831992379425 0 1 5 10 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_0 G r0_6))
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 3661864396560 1 5 10 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7))
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 10120387921680 1 5 9 8 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_1 G r1_10))
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 150642562721040 1 8 7 6 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_1 G r1_10))
              · exact Or.inr (fast10 129743354156065 0 1 7 2 3 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 9931947394320 1 4 5 3 2 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 r8_10 (r10_1 G r1_10))
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 10120387921680 1 5 9 8 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_1 G r1_10))
          · exact Or.inr (fast10 181421721478945 0 1 4 5 10 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_0 G b0_11))
  · rcases e34 G with r3_10|b3_10
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 3743220252705 0 1 10 3 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
      · rcases e2 G with r0_4|b0_4
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 495087869985 0 1 8 7 6 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 3805350020385 0 1 10 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 3669790113825 0 1 10 3 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 176074173010945 0 9 8 2 3 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_0 G b0_11))
        · rcases e32 G with r3_8|b3_8
          · rcases e5 G with r0_7|b0_7
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 8068501880865 0 1 5 3 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
              · rcases e38 G with r4_8|b4_8
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 436345270305 0 1 5 4 8 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 509359441185 0 1 5 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 427759260705 0 1 8 2 3 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) r5_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 427625567265 0 1 8 2 3 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_0 G r0_7))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 111083292475425 0 1 5 3 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 129779150902305 0 1 5 2 3 10 11 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_0 G r0_7))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 5534337230625 0 1 5 4 10 3 2 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 111778540552705 0 2 5 4 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 3326729471265 0 1 10 3 2 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                            · exact Or.inr (fast10 141464753877505 0 2 3 6 7 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 76384117481505 0 1 5 11 10 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                      · exact Or.inr (fast10 71096039798785 0 4 5 11 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 3816353187105 0 1 10 3 2 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                  · exact Or.inr (fast10 185969807721985 0 9 8 4 5 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e57 G with r8_11|b8_11
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 151075476952080 1 5 4 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_1 G r1_10))
                · rcases e24 G with r2_8|b2_8
                  · rcases e37 G with r4_7|b4_7
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 9930808780560 1 6 7 4 5 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_1 G r1_10))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 6636884424720 1 5 4 7 6 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_1 G r1_8))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 9931124336400 1 5 4 7 6 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 r8_10 (r10_1 G r1_10))
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 9922534410000 1 5 4 7 6 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_1 G r1_10))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 3326193714465 0 1 10 3 2 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 150663699060240 1 7 4 5 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_1 G r1_10))
                                  · exact Or.inr (fast10 148434986816545 0 1 7 2 3 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 167128509859105 0 1 6 3 2 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e58 G with r9_10|b9_10
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 113820931756065 0 1 5 4 8 11 10 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_0 G r0_3))
                          · rcases e14 G with r1_6|b1_6
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 572364191265 0 1 6 7 8 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 10466838738465 0 1 5 4 8 2 3 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_10 (r10_0 G r0_10))
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 10476268312080 1 6 7 5 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_1 G r1_10))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 8132674986000 1 3 5 4 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 95056225182480 1 3 2 8 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                                        · exact Or.inr (fast10 129743852906785 0 1 4 5 7 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 169326810575905 0 1 3 2 4 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 3603487544865 0 1 10 9 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 9915051762960 1 5 4 8 2 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_1 G r1_10))
                                    · rcases e48 G with r6_8|b6_8
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 9923643912720 1 2 3 5 4 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_1 G r1_10))
                                        · rcases e40 G with r4_10|b4_10
                                          · exact Or.inl (fast9 6843900698880 2 3 9 5 4 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_2 G r2_8))
                                          · exact Or.inr (fast10 131943100924705 0 1 2 3 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                      · rcases e59 G with r9_11|b9_11
                                        · exact Or.inl (fast9 151131311531280 1 5 4 8 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_1 G r1_10))
                                        · exact Or.inr (fast10 141245463208705 0 3 2 7 6 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                  · rcases e42 G with r5_6|b5_6
                                    · rcases e11 G with r1_3|b1_3
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 10476303294480 1 3 7 6 5 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_1 G r1_10))
                                        · exact Or.inr (fast10 148435741791265 0 1 6 2 3 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 148435775337505 0 1 3 2 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 148435735259425 0 1 6 5 4 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 129744575441185 0 1 6 4 5 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e6 G with r0_8|b0_8
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 132392370327585 0 1 5 4 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 148678887432225 0 1 9 5 4 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 150664854585360 1 5 4 3 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_1 G r1_10))
                                  · exact Or.inr (fast10 92567685985825 0 1 9 10 11 2 3 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 150664854585360 1 5 4 3 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_1 G r1_10))
                              · exact Or.inr (fast10 132604229988865 0 2 3 6 7 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e17 G with r1_9|b1_9
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 111295495421985 0 1 9 3 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_0 G r0_8))
                                · exact Or.inr (fast10 151321134388225 0 6 7 2 3 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                              · exact Or.inr (fast10 92567971067425 0 1 9 10 11 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 132604515070465 0 2 3 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 111355620268065 0 1 5 9 10 11 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                          · rcases e14 G with r1_6|b1_6
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 434923149345 0 1 6 7 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                              · exact Or.inr (fast10 148870700204545 0 2 5 4 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 186398410147105 0 1 6 7 2 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e50 G with r6_10|b6_10
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 94805082251520 2 3 9 5 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_2 G r2_8))
                              · exact Or.inr (fast10 106280382898945 0 3 2 6 7 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 130469379711745 0 3 2 7 6 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 148870697067265 0 3 2 4 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e42 G with r5_6|b5_6
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 131968577605665 0 1 5 6 7 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 3669924790305 0 1 10 3 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e54 G with r7_10|b7_10
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 10477123940880 1 2 3 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_1 G r1_10))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 57803120578560 3 8 11 10 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_3 G r3_9))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 10403823255585 0 1 5 6 7 8 9 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 169687833248545 0 1 2 8 9 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 130469633132545 0 5 4 6 7 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 111340461556225 0 2 8 9 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 151075479048225 0 1 4 5 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 123872850675745 0 1 4 5 6 7 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_2 G b2_11) b2_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 169477386077185 0 9 8 2 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 93086809196545 0 4 5 10 11 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e42 G with r5_6|b5_6
                · rcases e28 G with r3_4|b3_4
                  · rcases e21 G with r2_5|b2_5
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 76100253262080 2 3 9 11 10 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 10266989306640 1 3 2 5 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_1 G r1_10))
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 10047092459280 1 9 8 7 6 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_1 G r1_10))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 3317164972065 0 1 10 8 7 6 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                              · exact Or.inr (fast10 88186533882145 0 1 9 8 11 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_4 G b4_11) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 141464781141025 0 1 3 2 7 6 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 10047092916240 1 9 8 7 6 5 4 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_1 G r1_10))
                      · exact Or.inr (fast10 88187111736865 0 1 9 8 11 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_2 G b2_11) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 95147001933840 1 7 6 5 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_1 G r1_8))
                      · exact Or.inr (fast10 141464184443905 0 6 7 2 3 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 141464210728225 0 1 7 6 2 3 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                · rcases e11 G with r1_3|b1_3
                  · rcases e28 G with r3_4|b3_4
                    · rcases e35 G with r3_11|b3_11
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 10266989502480 1 3 4 5 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_1 G r1_10))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 76373117448720 1 2 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                            · exact Or.inr (fast10 141465036719905 0 1 4 5 6 7 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 141464502207265 0 1 2 7 6 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 141464750421505 0 4 5 6 7 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 141465323057665 0 2 3 4 5 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 141463428477985 0 1 3 2 6 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
          · rcases e50 G with r6_10|b6_10
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 10266988396560 1 4 5 3 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_1 G r1_10))
              · exact Or.inr (fast10 106280375256865 0 1 4 6 7 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 57902148781825 0 4 11 10 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e14 G with r1_6|b1_6
      · rcases e38 G with r4_8|b4_8
        · rcases e3 G with r0_5|b0_5
          · rcases e35 G with r3_11|b3_11
            · exact Or.inl (fast9 129764980457505 0 1 6 7 8 10 11 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_0 G r0_5))
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 6619678148385 0 1 6 7 8 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_0 G r0_5))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 572364191265 0 1 6 7 8 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 434924777505 0 1 6 7 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
                  · exact Or.inr (fast10 95284973697025 0 4 6 7 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 307246805520 1 2 3 9 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
            · exact Or.inr (fast10 111052698764065 0 1 2 3 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 93086554796545 0 2 3 10 11 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e38 G with r4_8|b4_8
        · rcases e43 G with r5_7|b5_7
          · rcases e24 G with r2_8|b2_8
            · rcases e3 G with r0_5|b0_5
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 3796761077025 0 1 10 8 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                · exact Or.inr (fast10 149122389206305 0 1 6 7 2 3 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 148435204924705 0 1 6 7 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 95283900086305 0 1 6 4 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 185819131578145 0 1 6 4 5 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 130468272428065 0 1 6 2 3 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_652 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (_b7_11 : G.blue 7 11) (r1_8 : G.red 1 8) (b4_11 : G.blue 4 11) (r5_9 : G.red 5 9) (b2_11 : G.blue 2 11) (b6_11 : G.blue 6 11) (r1_10 : G.red 1 10) (b2_7 : G.blue 2 7) (b0_9 : G.blue 0 9) (r5_8 : G.red 5 8) (b7_8 : G.blue 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e26 G with r2_10|b2_10
  · rcases e28 G with r3_4|b3_4
    · rcases e2 G with r0_4|b0_4
      · exact Or.inl (fast9 6893426280225 0 1 5 9 8 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_0 G r0_4))
      · rcases e42 G with r5_6|b5_6
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 290320699425 0 1 8 9 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e17 G with r1_9|b1_9
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 4411091281185 0 1 8 10 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_0 G r0_6))
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 8350007842320 1 7 6 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                · rcases e38 G with r4_8|b4_8
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 167486546994960 1 5 4 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 6833302947105 0 1 9 3 2 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 10046034704400 1 9 8 4 5 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_1 G r1_10))
                        · exact Or.inr (fast10 71096860894465 0 5 4 11 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 8350542616080 1 5 6 7 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 95146412820240 1 5 4 3 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_1 G r1_8))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 10183373125665 0 1 8 9 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 169767978157345 0 1 7 3 2 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 5720906429985 0 1 9 8 10 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 130330784908560 1 5 4 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                          · exact Or.inr (fast10 106069328745505 0 1 7 2 3 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 113250679739425 0 1 7 2 3 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
            · rcases e35 G with r3_11|b3_11
              · rcases e21 G with r2_5|b2_5
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 4411091281185 0 1 8 10 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 10411592148240 1 7 6 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 10329399785505 0 1 5 4 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_0 G r0_10))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 113537469929505 0 1 8 9 3 11 10 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_0 G r0_5))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 95146412820240 1 5 4 3 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_1 G r1_8))
                              · exact Or.inr (fast10 169833008400385 0 5 4 6 7 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 106279838517025 0 1 7 6 4 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 10112051738640 1 8 9 5 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_1 G r1_10))
                        · exact Or.inr (fast10 176147178817825 0 1 9 8 4 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 176146650433825 0 1 9 8 7 6 4 5 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 140962269993505 0 1 9 8 7 6 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · rcases e1 G with r0_3|b0_3
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 113610478098465 0 1 5 8 9 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 7984349878305 0 1 8 9 5 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
              · exact Or.inr (fast10 57902725661185 0 2 11 10 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 71096865202945 0 3 2 11 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e19 G with r1_11|b1_11
      · rcases e42 G with r5_6|b5_6
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 57690010182945 0 1 11 10 2 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
          · exact Or.inr (fast10 106281232975105 0 5 4 3 2 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 176073348712705 0 9 8 7 6 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 53504672945185 0 1 11 2 3 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
  · rcases e11 G with r1_3|b1_3
    · rcases e47 G with r5_11|b5_11
      · rcases e28 G with r3_4|b3_4
        · rcases e42 G with r5_6|b5_6
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 290320699425 0 1 8 9 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e10 G with r1_2|b1_2
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 8836732957200 1 2 3 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_1 G r1_8))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 130038733812240 1 2 3 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_1 G r1_4))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 150920863568400 1 2 8 9 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_1 G r1_10))
                    · exact Or.inr (fast10 130469631035425 0 1 4 6 7 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 93087091524385 0 1 2 10 11 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 74395400077825 0 2 10 11 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 185968947001345 0 9 8 7 6 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 74395399094785 0 2 10 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 111778788815905 0 1 3 2 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_653 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r1_8 : G.red 1 8) (b4_11 : G.blue 4 11) (r5_9 : G.red 5 9) (b2_11 : G.blue 2 11) (b6_11 : G.blue 6 11) (b1_10 : G.blue 1 10) (r3_7 : G.red 3 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · rcases e4 G with r0_6|b0_6
    · rcases e44 G with r5_8|b5_8
      · exact Or.inl (fast9 363078907425 0 1 5 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
      · rcases e58 G with r9_10|b9_10
        · exact Or.inl (fast9 4756827305505 0 1 8 10 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
        · exact Or.inr (fast10 179519304957985 0 1 10 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
    · rcases e28 G with r3_4|b3_4
      · rcases e5 G with r0_7|b0_7
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 414870427425 0 1 5 4 3 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 8068501880865 0 1 5 3 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
            · rcases e44 G with r5_8|b5_8
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57198502182945 0 1 11 10 8 5 4 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_0 G r0_7))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 427622237985 0 1 8 5 4 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 290185512225 0 1 8 9 2 5 4 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_0 G r0_7))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 444934931745 0 1 5 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 74255864104225 0 1 10 11 2 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                    · exact Or.inr (fast10 74247268033825 0 1 10 11 2 3 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_0 G b0_6))
              · rcases e7 G with r0_9|b0_9
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 92786594449185 0 1 8 10 11 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                  · exact Or.inr (fast10 74036805110305 0 1 10 11 9 8 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_0 G b0_2))
                · exact Or.inr (fast10 109578918756385 0 1 10 6 7 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e46 G with r5_10|b5_10
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 167568151364880 1 5 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 3888356812560 1 5 10 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 5029412370465 0 1 8 10 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
                · rcases e32 G with r3_8|b3_8
                  · rcases e44 G with r5_8|b5_8
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 10411004155425 0 1 5 4 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 3661612742160 1 5 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 130038728589345 0 1 5 9 8 10 11 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_0 G r0_4))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 589855672080 1 5 4 3 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_1 G r1_8))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 57829172977920 2 3 11 10 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
                                  · rcases e21 G with r2_5|b2_5
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 132254930265360 1 5 4 9 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 132229167605025 0 1 8 9 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 74247211386145 0 1 10 11 2 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 74393269503265 0 1 10 11 2 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 371635556385 0 1 5 4 9 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 92387014643745 0 1 5 10 11 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 158846200187425 0 1 6 7 5 4 9 8 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_2 G b2_11) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 144037439318305 0 1 10 6 7 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 74395148419105 0 1 10 11 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 315548198160 1 5 4 9 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_1 G r1_8))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 18878138145 0 1 5 8 6 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_0 G r0_4))
                                      · rcases e59 G with r9_11|b9_11
                                        · exact Or.inl (fast9 132392369210640 1 5 4 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                                        · rcases e6 G with r0_8|b0_8
                                          · exact Or.inl (fast9 40671401505 0 1 5 4 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 94590619296000 2 3 4 5 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7))
                                            · exact Or.inr (fast10 109514493263905 0 1 10 6 7 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 74356487706145 0 1 10 11 3 2 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 88649258067745 0 1 6 7 11 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 169694208493345 0 1 6 4 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e43 G with r5_7|b5_7
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 289751991585 0 1 8 9 2 6 7 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_0 G r0_5))
                                      · rcases e17 G with r1_9|b1_9
                                        · exact Or.inl (fast9 148666007442465 0 1 9 2 3 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 76384533754465 0 2 3 11 10 1 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 57610814392080 1 5 11 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_1 G r1_7))
                                      · exact Or.inr (fast10 75868326670945 0 2 3 11 10 1 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                  · rcases e37 G with r4_7|b4_7
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 589855672080 1 5 4 3 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_1 G r1_8))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 289920214305 0 1 8 9 2 3 4 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 r4_7 (r7_5 G r5_7) (r5_0 G r0_5))
                                        · rcases e39 G with r4_9|b4_9
                                          · rcases e30 G with r3_6|b3_6
                                            · exact Or.inl (fast9 590107591440 1 5 2 3 6 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_1 G r1_8))
                                            · rcases e38 G with r4_8|b4_8
                                              · rcases e24 G with r2_8|b2_8
                                                · rcases e15 G with r1_7|b1_7
                                                  · rcases e2 G with r0_4|b0_4
                                                    · exact Or.inl (fast9 580898084385 0 1 5 7 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                    · rcases e54 G with r7_10|b7_10
                                                      · exact Or.inl (fast9 9240892884240 1 5 4 3 2 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_1 G r1_7))
                                                      · exact Or.inr (fast10 144037191972385 0 1 10 7 6 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 148435490124385 0 2 3 6 7 1 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 106279021606945 0 1 6 4 5 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 106279023957025 0 1 6 2 3 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 141098323712545 0 1 6 8 9 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 144037440297505 0 1 10 6 7 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 144037439314465 0 1 10 6 7 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 74393269503265 0 1 10 11 2 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 109578918756385 0 1 10 6 7 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 109578909943585 0 1 10 6 7 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e35 G with r3_11|b3_11
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 132254930265360 1 5 4 9 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
              · rcases e48 G with r6_8|b6_8
                · rcases e32 G with r3_8|b3_8
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 654566510625 0 1 5 4 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e30 G with r3_6|b3_6
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 10411004155425 0 1 5 4 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 298336223265 0 1 5 9 8 6 7 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_0 G r0_4))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 590107330320 1 5 4 3 6 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_1 G r1_8))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 315800708385 0 1 5 9 2 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                · exact Or.inr (fast10 74330432603425 0 1 10 11 2 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 108854491055905 0 1 10 5 4 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 179665079959585 0 1 10 5 4 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 179662781516065 0 1 10 5 4 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 179665331617825 0 1 10 5 4 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 144038007511585 0 1 10 5 4 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · rcases e42 G with r5_6|b5_6
        · rcases e52 G with r7_8|b7_8
          · rcases e46 G with r5_10|b5_10
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 167569275244560 1 5 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 10412413181985 0 1 5 6 7 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 632524142625 0 1 8 7 6 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e24 G with r2_8|b2_8
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 4834257307425 0 1 5 10 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 149079727284480 2 3 5 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 315548198160 1 5 4 9 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_1 G r1_8))
                              · exact Or.inr (fast10 74393263236385 0 1 10 11 2 3 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                            · rcases e32 G with r3_8|b3_8
                              · rcases e48 G with r6_8|b6_8
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 14621955105 0 1 8 2 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 452987995425 0 1 5 3 2 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e35 G with r3_11|b3_11
                                          · exact Or.inl (fast9 73708200810000 1 5 10 11 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_1 G r1_8))
                                          · rcases e54 G with r7_10|b7_10
                                            · exact Or.inl (fast9 3888105158160 1 5 10 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                                            · exact Or.inr (fast10 149097189487105 0 2 3 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 74328788465185 0 1 10 11 6 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 74357024449825 0 1 10 11 2 3 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 74393263236385 0 1 10 11 2 3 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 74247268033825 0 1 10 11 2 3 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 74393212844065 0 1 10 11 6 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 74393137407265 0 1 10 11 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 144038611478305 0 1 10 5 4 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · rcases e59 G with r9_11|b9_11
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 149078906572800 3 7 6 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9))
              · exact Or.inr (fast10 73704222975265 0 1 10 11 2 3 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 289785537825 0 1 8 9 2 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
              · exact Or.inr (fast10 74038670589985 0 1 10 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 73668729805345 0 1 10 11 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
  · rcases e38 G with r4_8|b4_8
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 436093612065 0 1 5 4 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
      · rcases e44 G with r5_8|b5_8
        · rcases e48 G with r6_8|b6_8
          · rcases e28 G with r3_4|b3_4
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 444935196705 0 1 5 4 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
              · rcases e21 G with r2_5|b2_5
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 654566249505 0 1 5 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 9931695608865 0 1 5 2 3 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 36091548705 0 1 5 2 3 7 6 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_0 G r0_4))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e34 G with r3_10|b3_10
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 57215274735120 1 5 11 10 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_1 G r1_8))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 150994465198080 3 7 6 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 75906973458465 0 1 5 11 10 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 74330432603425 0 1 10 11 2 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 74247268033825 0 1 10 11 2 3 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_0 G b0_6))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e52 G with r7_8|b7_8
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 580954509345 0 1 6 7 3 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 495340511265 0 1 8 6 7 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 95177600038945 0 1 6 7 11 10 3 2 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_0 G b0_4))
                              · exact Or.inr (fast10 3743215666465 0 1 10 3 2 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                            · exact Or.inr (fast10 108853675509025 0 1 10 3 2 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e34 G with r3_10|b3_10
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 167157277147920 1 5 2 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 130314484588800 2 3 7 6 8 10 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_2 G r2_5))
                                · rcases e23 G with r2_7|b2_7
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 581266609185 0 1 5 2 7 6 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 509107061520 1 5 2 3 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 74240933372160 2 3 10 11 8 4 5 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_2 G r2_7))
                                        · exact Or.inr (fast10 106132992731425 0 1 6 4 5 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 74356744390945 0 1 10 11 5 4 6 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 108854494381345 0 1 10 3 2 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 74288024914465 0 1 10 11 5 4 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_0 G b0_2))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 654566510625 0 1 5 4 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 74355925518625 0 1 10 11 7 6 4 5 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_0 G b0_9))
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 641933279265 0 1 5 4 8 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 74355917162785 0 1 10 11 7 6 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_0 G b0_9))
          · rcases e1 G with r0_3|b0_3
            · rcases e21 G with r2_5|b2_5
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57196087253025 0 1 11 10 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                · rcases e47 G with r5_11|b5_11
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 6620812972065 0 1 5 4 8 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e28 G with r3_4|b3_4
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 22606682145 0 1 6 7 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 572962148385 0 1 5 4 8 7 6 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_0 G r0_3))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 581518267425 0 1 5 2 6 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 76373112164385 0 1 5 11 10 8 9 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_0 G r0_3))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 92374132887585 0 1 8 10 11 5 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 74320238152225 0 1 10 11 4 5 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                        · exact Or.inr (fast10 74255857706785 0 1 10 11 4 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                      · exact Or.inr (fast10 74322094131745 0 1 10 11 4 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · exact Or.inr (fast10 74320237169185 0 1 10 11 5 4 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · exact Or.inr (fast10 74255863973665 0 1 10 11 4 5 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
            · exact Or.inr (fast10 74247200680225 0 1 10 11 4 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 74109837444385 0 1 10 11 2 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_0 G b0_6))
    · exact Or.inr (fast10 74321557391905 0 1 10 11 7 6 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))

theorem b910_654 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r1_8 : G.red 1 8) (b4_11 : G.blue 4 11) (r5_9 : G.red 5 9) (b2_11 : G.blue 2 11) (b6_11 : G.blue 6 11) (b1_10 : G.blue 1 10) (b3_7 : G.blue 3 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · rcases e7 G with r0_9|b0_9
    · rcases e38 G with r4_8|b4_8
      · rcases e42 G with r5_6|b5_6
        · rcases e23 G with r2_7|b2_7
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 15188911905 0 1 8 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e35 G with r3_11|b3_11
              · exact Or.inl (fast9 130382325645345 0 1 5 4 8 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_0 G r0_9))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 632976344865 0 1 8 4 5 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 73669334885665 0 1 10 11 2 3 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
          · rcases e35 G with r3_11|b3_11
            · exact Or.inl (fast9 130382325645345 0 1 5 4 8 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_0 G r0_9))
            · rcases e21 G with r2_5|b2_5
              · rcases e58 G with r9_10|b9_10
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57814562537505 0 1 11 10 8 4 5 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_0 G r0_9))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 7237023336225 0 1 5 4 8 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 92990343251745 0 1 8 10 11 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 179222133363745 0 1 10 2 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 632524146465 0 1 8 7 6 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 144334104074785 0 1 10 9 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 73669017098785 0 1 10 11 3 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
        · exact Or.inr (fast10 73669550643745 0 1 10 11 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · rcases e24 G with r2_8|b2_8
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 149078318007585 0 1 5 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 6141807658785 0 1 4 5 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
            · exact Or.inr (fast10 105916158679585 0 1 4 8 9 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · rcases e17 G with r1_9|b1_9
          · rcases e2 G with r0_4|b0_4
            · rcases e25 G with r2_9|b2_9
              · rcases e42 G with r5_6|b5_6
                · rcases e53 G with r7_9|b7_9
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 4754537805345 0 1 8 10 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 179519046579745 0 1 10 9 8 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 74257669622305 0 1 10 11 4 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                · exact Or.inr (fast10 73669550643745 0 1 10 11 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 74321557391905 0 1 10 11 7 6 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
            · exact Or.inr (fast10 73707628951585 0 1 10 11 6 7 3 2 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_0 G b0_4))
          · exact Or.inr (fast10 176147212625185 0 1 9 8 2 3 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_0 G b0_11))
    · rcases e44 G with r5_8|b5_8
      · rcases e24 G with r2_8|b2_8
        · rcases e39 G with r4_9|b4_9
          · rcases e48 G with r6_8|b6_8
            · rcases e3 G with r0_5|b0_5
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 564059469345 0 1 8 6 7 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57745844762145 0 1 11 10 8 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 92852907958305 0 1 8 10 11 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 493998335265 0 1 8 6 2 3 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 376215724065 0 1 5 4 9 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                              · rcases e47 G with r5_11|b5_11
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 148721842017825 0 1 8 9 3 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 371641565985 0 1 2 3 9 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                    · rcases e52 G with r7_8|b7_8
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 378111551265 0 1 5 4 9 3 2 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_0 G r0_6))
                                        · rcases e21 G with r2_5|b2_5
                                          · rcases e8 G with r0_10|b0_10
                                            · exact Or.inl (fast9 10273565206305 0 1 5 4 9 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                                            · rcases e14 G with r1_6|b1_6
                                              · exact Or.inl (fast9 572364191265 0 1 6 7 8 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                              · rcases e42 G with r5_6|b5_6
                                                · rcases e57 G with r8_11|b8_11
                                                  · rcases e50 G with r6_10|b6_10
                                                    · exact Or.inl (fast9 148678989062400 2 3 9 4 5 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8))
                                                    · rcases e54 G with r7_10|b7_10
                                                      · exact Or.inl (fast9 9042891383040 2 3 9 4 5 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_2 G r2_8))
                                                      · rcases e58 G with r9_10|b9_10
                                                        · exact Or.inl (fast9 148859280970785 0 1 8 2 3 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                                        · exact Or.inr (fast10 151321731089185 0 1 2 3 7 6 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 141464781144865 0 1 2 3 7 6 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 169326241399585 0 1 2 3 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 73670122296865 0 1 10 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 88689045029665 0 1 2 3 11 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 73670086531105 0 1 10 11 5 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_7 (b7_0 G b0_7))
                            · exact Or.inr (fast10 74395108279585 0 1 10 11 2 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 74394857112865 0 1 10 11 2 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 73669518203425 0 1 10 11 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 73669303428385 0 1 10 11 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 74395141825825 0 1 10 11 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 74356487709985 0 1 10 11 2 3 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 74394823063585 0 1 10 11 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 74394580221985 0 1 10 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 179222379596065 0 1 10 5 4 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))

theorem b910_655 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r1_8 : G.red 1 8) (b4_11 : G.blue 4 11) (b5_9 : G.blue 5 9) (r3_7 : G.red 3 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e24 G with r2_8|b2_8
  · rcases e4 G with r0_6|b0_6
    · rcases e51 G with r6_11|b6_11
      · exact Or.inl (fast9 148459993711905 0 1 5 3 2 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
      · rcases e37 G with r4_7|b4_7
        · exact Or.inl (fast9 15190152225 0 1 8 2 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
        · rcases e32 G with r3_8|b3_8
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 5525629857825 0 1 5 4 10 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e17 G with r1_9|b1_9
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 7724652840225 0 1 5 3 2 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                · rcases e25 G with r2_9|b2_9
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 28071720225 0 1 5 4 2 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 225041805345 0 1 9 8 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 444683273505 0 1 5 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 3661610645025 0 1 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 179665080942625 0 1 10 4 5 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 186189101597185 0 2 4 5 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57198377989665 0 1 11 10 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 57794531625505 0 1 11 10 7 6 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_0 G b0_2))
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 371668829985 0 1 5 3 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                · exact Or.inr (fast10 129951085169185 0 1 9 5 4 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
          · exact Or.inr (fast10 176285194596865 0 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
    · rcases e18 G with r1_10|b1_10
      · rcases e51 G with r6_11|b6_11
        · rcases e37 G with r4_7|b4_7
          · exact Or.inl (fast9 131981496295680 2 3 5 4 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
          · rcases e32 G with r3_8|b3_8
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 129766400213025 0 1 5 3 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 131981496041505 0 1 5 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e26 G with r2_10|b2_10
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 150909701279760 1 5 4 9 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 150634823373840 1 5 4 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 113839267917840 1 5 3 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 131981495189520 1 5 4 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                          · exact Or.inr (fast10 148848975819265 0 2 3 4 5 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 74330155713025 0 2 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 176285194596865 0 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
        · rcases e32 G with r3_8|b3_8
          · rcases e37 G with r4_7|b4_7
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 9906213503760 1 8 2 3 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_1 G r1_10))
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 452131518480 1 5 4 7 6 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_8 (r8_1 G r1_8))
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 9931124340240 1 5 4 7 6 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_1 G r1_10))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e34 G with r3_10|b3_10
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 39785429025 0 1 6 7 4 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_0 G r0_8))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 131981126096400 1 5 4 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 131981395648545 0 1 5 4 7 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 3339208507425 0 1 10 3 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                · exact Or.inr (fast10 141098322729505 0 1 6 8 9 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 131981395648545 0 1 5 4 7 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                            · exact Or.inr (fast10 70886730576385 0 2 3 11 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 39785429025 0 1 6 7 4 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 132216329247265 0 1 6 9 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 9931124336400 1 5 4 7 6 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 r8_10 (r10_1 G r1_10))
                      · exact Or.inr (fast10 106215959376385 0 2 3 6 7 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e6 G with r0_8|b0_8
              · rcases e50 G with r6_10|b6_10
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 5538195996705 0 1 5 4 10 6 7 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_0 G r0_8))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 75906939912225 0 1 5 11 10 6 7 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_0 G r0_8))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 3888354715425 0 1 10 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e44 G with r5_8|b5_8
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 111090201560865 0 1 7 6 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 111090201557025 0 1 7 6 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_0 G r0_8))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 8836480192545 0 1 4 5 3 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                · exact Or.inr (fast10 141083673851425 0 1 4 5 9 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 148659997377025 0 2 9 8 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 95177356544545 0 1 7 6 11 10 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_0 G b0_2))
                · rcases e25 G with r2_9|b2_9
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 589822977825 0 1 5 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 132392370062625 0 1 5 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 131980053468705 0 1 5 4 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 74255694849825 0 1 10 11 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e15 G with r1_7|b1_7
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 589856524065 0 1 5 3 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 151075476948240 1 5 4 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_1 G r1_10))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 589221480225 0 1 7 3 5 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 8836730867745 0 1 5 4 3 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 132313350603265 0 2 4 5 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 176511687995905 0 2 3 6 7 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                              · rcases e35 G with r3_11|b3_11
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 131980053472545 0 1 5 4 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 111532592138785 0 1 7 6 10 11 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                · exact Or.inr (fast10 148434981263905 0 1 7 4 5 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e57 G with r8_11|b8_11
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 150802039587600 1 9 2 3 7 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_1 G r1_10))
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 148885044479265 0 1 5 3 2 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                              · exact Or.inr (fast10 92565243730465 0 1 9 10 11 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 141182459195905 0 2 3 4 5 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 176366797730305 0 2 3 4 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 57213265999905 0 1 11 10 4 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_0 G r0_8))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e44 G with r5_8|b5_8
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 31197845025 0 1 6 7 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 589541363745 0 1 6 7 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 39787648545 0 1 6 7 3 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                                  · rcases e52 G with r7_8|b7_8
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 131981180424225 0 1 6 7 3 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 148474136911905 0 1 5 6 7 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                          · rcases e38 G with r4_8|b4_8
                                            · exact Or.inl (fast9 94577480658960 1 5 4 8 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_1 G r1_6))
                                            · rcases e11 G with r1_3|b1_3
                                              · rcases e54 G with r7_10|b7_10
                                                · exact Or.inl (fast9 113273473086480 1 5 3 2 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                                                · exact Or.inr (fast10 186043074937345 0 2 9 8 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 176268015711265 0 1 3 2 9 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                        · rcases e11 G with r1_3|b1_3
                                          · rcases e28 G with r3_4|b3_4
                                            · exact Or.inl (fast9 167156677689360 1 6 7 3 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                                            · exact Or.inr (fast10 141182459195905 0 2 3 4 5 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 158845244879905 0 1 3 2 4 5 9 8 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_6 G b6_11) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 186188849938945 0 2 4 5 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 148711534650625 0 4 5 9 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 186042822296065 0 2 9 8 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 95177608202785 0 1 6 7 11 10 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_0 G b0_2))
                    · exact Or.inr (fast10 57794783283745 0 1 11 10 6 7 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_0 G b0_2))
              · rcases e35 G with r3_11|b3_11
                · rcases e26 G with r2_10|b2_10
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 150929448072720 1 5 4 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 151066887025680 1 5 4 2 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_1 G r1_10))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e30 G with r3_6|b3_6
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 111066109473825 0 1 8 2 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e58 G with r9_10|b9_10
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 111063568315425 0 1 8 2 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 10476551427600 1 5 6 7 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_1 G r1_10))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 10476299769360 1 5 7 6 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_1 G r1_10))
                                    · rcases e27 G with r2_11|b2_11
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 113838947058960 1 6 7 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                                        · rcases e40 G with r4_10|b4_10
                                          · exact Or.inl (fast9 92947389576720 1 5 4 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                                          · exact Or.inr (fast10 95220557873185 0 1 6 7 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                      · rcases e11 G with r1_3|b1_3
                                        · rcases e50 G with r6_10|b6_10
                                          · rcases e28 G with r3_4|b3_4
                                            · exact Or.inl (fast9 8286437064720 1 5 4 3 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                                            · exact Or.inr (fast10 71031016875265 0 6 7 11 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 57837732954625 0 2 11 10 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 663413404705 0 1 3 2 4 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e14 G with r1_6|b1_6
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 9930807797520 1 6 7 5 4 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 r8_10 (r10_1 G r1_10))
                                    · exact Or.inr (fast10 132604267528705 0 2 4 5 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 148849227477505 0 2 3 4 5 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 95040169380385 0 1 6 7 11 10 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                          · exact Or.inr (fast10 106215959376385 0 2 3 6 7 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 93020511220225 0 2 3 10 11 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 74330407371265 0 2 10 11 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 71031872500225 0 2 3 11 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 176285194596865 0 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
      · rcases e32 G with r3_8|b3_8
        · rcases e6 G with r0_8|b0_8
          · rcases e25 G with r2_9|b2_9
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 131981496041505 0 1 5 3 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e28 G with r3_4|b3_4
                · rcases e52 G with r7_8|b7_8
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 589856524065 0 1 5 3 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 453239653665 0 1 5 3 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 589535008545 0 1 6 7 3 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_2 G r2_4) r2_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 57763015579425 0 1 11 10 3 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_2 G r2_4) r2_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 8836479209505 0 1 5 4 3 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 132392370062625 0 1 5 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 444532561185 0 1 5 4 2 9 8 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 74148456278305 0 1 10 11 4 5 9 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 132216329247265 0 1 6 9 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 74149767219745 0 1 10 11 7 6 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                  · exact Or.inr (fast10 74185265446945 0 1 10 11 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                · rcases e49 G with r6_9|b6_9
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 453239653665 0 1 5 3 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                    · exact Or.inr (fast10 74185265446945 0 1 10 11 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 74079687711265 0 1 10 11 6 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 74287206042145 0 1 10 11 7 6 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_0 G b0_2))
          · exact Or.inr (fast10 74330155712545 0 1 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 74182681795105 0 1 10 11 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · rcases e8 G with r0_10|b0_10
    · rcases e14 G with r1_6|b1_6
      · rcases e54 G with r7_10|b7_10
        · rcases e27 G with r2_11|b2_11
          · exact Or.inl (fast9 92948226143760 1 6 7 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
          · rcases e32 G with r3_8|b3_8
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 4834139009040 1 5 4 10 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_1 G r1_6))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 8068250222625 0 1 5 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                · exact Or.inr (fast10 148724421886465 0 2 8 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 176285194596865 0 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 186107498463745 0 2 8 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 88550472550945 0 1 6 7 11 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
    · exact Or.inr (fast10 169614824047105 0 2 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_656 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r1_8 : G.red 1 8) (b4_11 : G.blue 4 11) (b5_9 : G.blue 5 9) (b3_7 : G.blue 3 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · rcases e57 G with r8_11|b8_11
    · rcases e24 G with r2_8|b2_8
      · rcases e58 G with r9_10|b9_10
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 7724904498465 0 1 5 3 2 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 8286438170880 2 3 5 4 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
            · rcases e17 G with r1_9|b1_9
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 9303053321505 0 1 5 3 2 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_0 G r0_6))
                · rcases e6 G with r0_8|b0_8
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 8836478944545 0 1 5 3 2 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 5948533143585 0 1 5 4 10 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_0 G r0_8))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 148885044479265 0 1 5 3 2 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                          · exact Or.inr (fast10 186230628697345 0 6 7 3 2 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 176285194596865 0 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 92947389576720 1 5 4 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                      · exact Or.inr (fast10 95220507554305 0 2 3 7 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 106215388955905 0 6 7 3 2 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e26 G with r2_10|b2_10
                · rcases e40 G with r4_10|b4_10
                  · rcases e48 G with r6_8|b6_8
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 9303053321505 0 1 5 3 2 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_0 G r0_6))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 8132925338640 1 5 3 2 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 92947389576720 1 5 4 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                          · exact Or.inr (fast10 176130003142945 0 1 9 5 4 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 176429833204225 0 2 3 7 6 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 129950682552865 0 1 9 5 4 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 150841235671585 0 1 9 5 4 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
        · exact Or.inr (fast10 186368386281985 0 2 3 7 6 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e15 G with r1_7|b1_7
        · exact Or.inl (fast9 113548602650640 1 5 3 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
        · exact Or.inr (fast10 176429480887585 0 1 7 3 2 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
    · exact Or.inr (fast10 176511436337665 0 2 3 7 6 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_0 G b0_11))
  · rcases e24 G with r2_8|b2_8
    · rcases e7 G with r0_9|b0_9
      · rcases e48 G with r6_8|b6_8
        · rcases e58 G with r9_10|b9_10
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 132585643590945 0 1 5 3 2 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
            · exact Or.inr (fast10 176511436337665 0 2 3 7 6 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 186368386281985 0 2 3 7 6 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 176429833204225 0 2 3 7 6 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 130430734447105 0 2 3 7 6 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
    · exact Or.inr (fast10 111712980640000 2 3 7 6 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))

theorem b910_657 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (b1_8 : G.blue 1 8) (r4_9 : G.red 4 9) (r2_5 : G.red 2 5) (r3_10 : G.red 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · rcases e4 G with r0_6|b0_6
    · exact Or.inl (fast9 148803591094305 0 1 5 3 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
    · rcases e15 G with r1_7|b1_7
      · exact Or.inl (fast9 130041277067280 1 5 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
      · rcases e23 G with r2_7|b2_7
        · exact Or.inl (fast9 130041277067520 2 5 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
        · rcases e58 G with r9_10|b9_10
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 129744925381665 0 1 5 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 92567124844800 2 3 9 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
              · rcases e32 G with r3_8|b3_8
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 111340711584000 2 3 8 9 10 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 148868014555920 1 5 2 3 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_1 G r1_6))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 7185483912225 0 1 5 2 3 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 113457023688960 2 3 9 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 76373168759040 2 3 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                              · exact Or.inr (fast10 289245993505 0 1 8 9 7 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 92853008605440 2 3 8 10 11 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                          · exact Or.inr (fast10 186106930266145 0 1 8 9 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 150978420556560 1 5 2 3 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 151066887275280 1 5 2 3 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_1 G r1_10))
                          · exact Or.inr (fast10 141026600131105 0 1 8 9 7 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 73669334881825 0 1 10 11 3 2 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                · rcases e45 G with r5_9|b5_9
                  · rcases e40 G with r4_10|b4_10
                    · rcases e26 G with r2_10|b2_10
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 150931176956160 2 3 5 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 7185483912225 0 1 5 2 3 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 95108638122240 2 3 7 6 11 10 4 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_5 G r5_9) (r5_2 G r2_5))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 150978421858560 2 3 5 4 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 150840985002240 2 3 9 4 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10))
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 148803590046480 1 5 2 3 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_1 G r1_6))
                                        · exact Or.inr (fast10 517062564385 0 1 6 4 5 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 516306606625 0 1 7 5 4 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 175936483378465 0 1 8 3 2 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 185831969473825 0 1 8 3 2 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e49 G with r6_9|b6_9
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 8066830967040 2 3 7 6 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 94794300268800 2 3 9 6 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                              · exact Or.inr (fast10 185844107671585 0 1 7 6 4 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186187704727585 0 1 7 6 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 185844045740065 0 1 7 4 5 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185832078591265 0 1 8 3 2 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 507788219425 0 1 7 2 3 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 76373168759040 2 3 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
            · exact Or.inr (fast10 111340484073505 0 1 8 9 10 11 7 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_6 (b6_0 G b0_6))
  · rcases e28 G with r3_4|b3_4
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 10411004285985 0 1 5 2 3 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
      · rcases e53 G with r7_9|b7_9
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 483338376225 0 1 5 2 3 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 7179309437985 0 1 5 2 3 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 6006664872720 1 5 2 3 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
              · rcases e35 G with r3_11|b3_11
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 76375409045760 2 5 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                  · rcases e31 G with r3_7|b3_7
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 167568151495440 1 5 2 3 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 3798455558400 2 3 10 8 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 6005246664960 2 3 7 6 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                            · rcases e20 G with r2_4|b2_4
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 590293001505 0 1 5 4 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 3661049176320 2 3 10 8 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4))
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 113902535005200 1 5 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 130039539114240 2 3 7 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                      · rcases e38 G with r4_8|b4_8
                                        · rcases e2 G with r0_4|b0_4
                                          · exact Or.inl (fast9 517010445345 0 1 5 2 3 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (fast9 57748258955520 2 3 11 10 8 4 5 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_2 G r2_7))
                                            · rcases e32 G with r3_8|b3_8
                                              · rcases e54 G with r7_10|b7_10
                                                · exact Or.inl (fast9 57618338423040 2 3 11 10 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                                                · exact Or.inr (fast10 150859207278625 0 1 9 8 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 169337785107745 0 1 8 3 2 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 169550400520225 0 1 9 8 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 148803440381985 0 1 5 4 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 57610419052800 2 3 11 10 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5))
                                  · rcases e58 G with r9_10|b9_10
                                    · rcases e59 G with r9_11|b9_11
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 113902535857185 0 1 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e15 G with r1_7|b1_7
                                          · exact Or.inl (fast9 95140238607120 1 5 2 3 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_1 G r1_7))
                                          · exact Or.inr (fast10 75867216193825 0 1 7 11 10 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 88248801601825 0 1 8 9 11 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 5785429518625 0 1 8 9 10 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 113838111347745 0 1 5 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                        · rcases e45 G with r5_9|b5_9
                          · rcases e49 G with r6_9|b6_9
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 6006916530960 1 5 2 3 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                              · rcases e47 G with r5_11|b5_11
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 95140240892160 2 3 4 5 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7))
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 148847553880320 2 3 4 7 6 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                                    · rcases e25 G with r2_9|b2_9
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 7176894108705 0 1 5 2 3 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                        · rcases e46 G with r5_10|b5_10
                                          · rcases e52 G with r7_8|b7_8
                                            · exact Or.inl (fast9 6143820898560 2 3 4 5 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_2 G r2_9))
                                            · rcases e48 G with r6_8|b6_8
                                              · exact Or.inl (fast9 6144072556800 2 3 4 5 10 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_2 G r2_9))
                                              · rcases e7 G with r0_9|b0_9
                                                · exact Or.inl (fast9 113902535857185 0 1 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                · rcases e42 G with r5_6|b5_6
                                                  · exact Or.inl (fast9 57610419052800 2 3 11 10 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5))
                                                  · rcases e10 G with r1_2|b1_2
                                                    · exact Or.inl (fast9 148803446649360 1 2 3 4 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5))
                                                    · exact Or.inr (fast10 727333618465 0 1 2 3 7 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 185819134907425 0 1 6 2 3 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 169614566778145 0 1 8 9 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169325705512225 0 1 7 3 2 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169614784886305 0 1 8 9 6 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 290570278945 0 1 8 9 5 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 111341239048225 0 1 8 9 10 11 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_7 (b7_0 G b0_7))
                · rcases e45 G with r5_9|b5_9
                  · rcases e20 G with r2_4|b2_4
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 167568151495440 1 5 2 3 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 6006666051840 2 4 5 3 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 6834459582720 2 3 9 7 6 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                            · rcases e58 G with r9_10|b9_10
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 8349419857185 0 1 5 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 7179308586000 1 5 4 2 3 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_1 G r1_7))
                                  · exact Or.inr (fast10 76594131513985 0 2 3 11 10 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7) b1_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 146524789053985 0 1 8 9 10 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 169337780799265 0 1 8 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e59 G with r9_11|b9_11
                        · rcases e49 G with r6_9|b6_9
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 3798203900160 2 3 10 8 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                            · exact Or.inr (fast10 169338833635105 0 1 8 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169612637800225 0 1 8 9 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 88251528931105 0 1 8 9 11 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 140753213158945 0 1 8 5 4 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e47 G with r5_11|b5_11
          · rcases e11 G with r1_3|b1_3
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 132254934577185 0 1 3 9 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 148803446645520 1 3 2 4 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5))
                · rcases e30 G with r3_6|b3_6
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 111276318658560 3 4 9 8 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_3 G r3_6))
                    · exact Or.inr (fast10 169614036631585 0 1 8 9 7 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 148803446648865 0 1 3 4 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                    · exact Or.inr (fast10 289216755745 0 1 8 9 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 169760595653185 0 2 3 1 8 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169614005174305 0 1 8 9 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e59 G with r9_11|b9_11
      · rcases e6 G with r0_8|b0_8
        · exact Or.inl (fast9 132392370066465 0 1 5 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
        · rcases e53 G with r7_9|b7_9
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 6006665920545 0 1 5 3 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
            · rcases e26 G with r2_10|b2_10
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 6006664872720 1 5 2 3 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 7179309437985 0 1 5 2 3 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151139902309665 0 1 5 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 10275293241600 2 3 5 4 9 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_2 G r2_10))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 76375410090240 2 3 5 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 10412130443520 2 3 6 7 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 132375190213665 0 1 5 2 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 74051149635840 2 3 10 11 9 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_2 G r2_8))
                                      · exact Or.inr (fast10 169339940787745 0 1 8 4 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 290603825185 0 1 8 9 5 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 105567418358305 0 1 8 6 7 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e27 G with r2_11|b2_11
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 7176894108705 0 1 5 2 3 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 10412697334800 1 5 3 2 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                                · exact Or.inr (fast10 169326996247585 0 1 6 2 3 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169325920417825 0 1 6 7 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 73668981463585 0 1 10 11 6 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e42 G with r5_6|b5_6
                        · rcases e40 G with r4_10|b4_10
                          · rcases e47 G with r5_11|b5_11
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 6006666174720 2 3 5 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 111259390583040 2 3 9 4 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_2 G r2_7))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 10309333973025 0 1 5 6 7 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169339940918305 0 1 8 2 3 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 88005010753825 0 1 6 7 11 5 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 94602074229025 0 1 6 7 11 10 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 175937303237665 0 1 8 2 3 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 94559131965985 0 1 6 7 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · rcases e52 G with r7_8|b7_8
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 3798203900160 2 3 10 8 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                  · exact Or.inr (fast10 186105312213025 0 1 8 9 6 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 185831508047905 0 1 8 7 6 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e27 G with r2_11|b2_11
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 115964120155425 0 1 5 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e42 G with r5_6|b5_6
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 3661870014720 2 3 10 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 76373118427920 1 3 2 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5))
                    · exact Or.inr (fast10 169760595653185 0 2 3 1 8 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 289213553185 0 1 8 9 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 176211066587425 0 1 8 9 7 6 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 88250421647905 0 1 8 9 11 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_658 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (b1_8 : G.blue 1 8) (_r4_9 : G.red 4 9) (r2_5 : G.red 2 5) (b3_10 : G.blue 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · rcases e38 G with r4_8|b4_8
    · rcases e54 G with r7_10|b7_10
      · exact Or.inl (fast9 6834712224000 2 3 9 6 7 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 94794300268800 2 3 9 6 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
        · rcases e59 G with r9_11|b9_11
          · rcases e53 G with r7_9|b7_9
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 130316022054945 0 1 5 4 8 10 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_0 G r0_7))
              · rcases e44 G with r5_8|b5_8
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 130313757130785 0 1 5 4 8 10 11 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_0 G r0_6))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 130316022063360 2 3 5 4 8 10 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_2 G r2_7))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 113628788302080 2 3 6 7 9 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_2 G r2_5))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e25 G with r2_9|b2_9
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 111551443042320 1 5 4 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e58 G with r9_10|b9_10
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 148804318798080 2 3 7 6 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 7101882835200 2 3 5 4 8 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                                    · rcases e3 G with r0_5|b0_5
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 148804570447905 0 1 6 7 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                        · rcases e7 G with r0_9|b0_9
                                          · rcases e10 G with r1_2|b1_2
                                            · exact Or.inl (fast9 9444638737185 0 1 2 3 5 4 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                            · rcases e43 G with r5_7|b5_7
                                              · rcases e11 G with r1_3|b1_3
                                                · exact Or.inl (fast9 9444638733345 0 1 3 2 5 4 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                                · rcases e19 G with r1_11|b1_11
                                                  · exact Or.inl (fast9 57814562506785 0 1 11 10 8 4 5 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) r2_9 (r9_0 G r0_9))
                                                  · rcases e46 G with r5_10|b5_10
                                                    · rcases e27 G with r2_11|b2_11
                                                      · exact Or.inl (fast9 113902535853345 0 1 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                      · rcases e35 G with r3_11|b3_11
                                                        · exact Or.inl (fast9 113902535857185 0 1 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                        · rcases e1 G with r0_3|b0_3
                                                          · exact Or.inl (fast9 7099584387105 0 1 5 4 8 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                                          · rcases e42 G with r5_6|b5_6
                                                            · rcases e24 G with r2_8|b2_8
                                                              · exact Or.inl (fast9 149078318007585 0 1 5 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                              · rcases e17 G with r1_9|b1_9
                                                                · rcases e32 G with r3_8|b3_8
                                                                  · exact Or.inl (fast9 149078318011425 0 1 5 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                                  · rcases e40 G with r4_10|b4_10
                                                                    · rcases e2 G with r0_4|b0_4
                                                                      · exact Or.inl (fast9 9238478410785 0 1 5 2 3 9 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                                                      · exact Or.inr (fast10 129757556134945 0 1 8 2 3 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                                                    · exact Or.inr (fast10 185832078595105 0 1 8 2 3 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                                                                · exact Or.inr (fast10 186043068343585 0 1 9 8 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                            · rcases e12 G with r1_4|b1_4
                                                              · rcases e20 G with r2_4|b2_4
                                                                · exact Or.inl (fast9 620495066145 0 1 4 2 3 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                                                · exact Or.inr (fast10 185819450344225 0 1 2 4 5 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_0 G b0_11))
                                                              · exact Or.inr (fast10 185819700885025 0 1 4 5 6 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 167128543413025 0 1 2 3 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 185819704214305 0 1 2 3 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 93086805930625 0 2 3 10 11 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7) b1_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 129743322698785 0 1 7 2 3 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 181709479896865 0 1 8 9 10 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 129743354156065 0 1 7 2 3 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 186107492853025 0 1 8 9 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 290570275105 0 1 8 9 5 4 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 8810962197025 0 1 8 5 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 132230601021985 0 1 8 9 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 97046765804065 0 1 8 9 11 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 131955975035425 0 1 8 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 132230852680225 0 1 8 9 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))

theorem b910_659 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (b1_8 : G.blue 1 8) (r4_9 : G.red 4 9) (b2_5 : G.blue 2 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e59 G with r9_11|b9_11
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 8068250222625 0 1 5 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
      · rcases e32 G with r3_8|b3_8
        · rcases e25 G with r2_9|b2_9
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 9240893736225 0 1 5 3 2 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 8068249170960 1 5 3 2 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 10273565210145 0 1 5 4 9 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_8 r8_10 (r10_0 G r0_10))
                · rcases e11 G with r1_3|b1_3
                  · rcases e31 G with r3_7|b3_7
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 6895445222160 1 3 2 9 8 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_1 G r1_5))
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 94862952637200 1 3 2 9 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 57657093791760 1 3 11 10 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5))
                            · exact Or.inr (fast10 140752962483745 0 1 8 4 5 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 169760850706945 0 2 5 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169326994028065 0 1 6 4 5 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169327061251105 0 1 3 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 176212180141345 0 1 8 9 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 175937302250785 0 1 8 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
    · exact Or.inr (fast10 88250431048225 0 1 8 9 11 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
  · rcases e24 G with r2_8|b2_8
    · rcases e59 G with r9_11|b9_11
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 111548900582160 1 3 2 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5))
        · exact Or.inr (fast10 185819735667745 0 1 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 88250431048225 0 1 8 9 11 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
    · exact Or.inr (fast10 185832620557345 0 1 8 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_660 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (b1_8 : G.blue 1 8) (b4_9 : G.blue 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e26 G with r2_10|b2_10
  · rcases e54 G with r7_10|b7_10
    · rcases e35 G with r3_11|b3_11
      · rcases e4 G with r0_6|b0_6
        · exact Or.inl (fast9 8068250222625 0 1 5 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
        · rcases e21 G with r2_5|b2_5
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 113902535857185 0 1 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 111639088100385 0 1 5 2 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e30 G with r3_6|b3_6
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 9240893740065 0 1 5 2 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 10412131426560 2 3 6 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 8068249174800 1 5 2 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                        · rcases e28 G with r3_4|b3_4
                          · rcases e47 G with r5_11|b5_11
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 10267241160960 2 3 4 5 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_2 G r2_10))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 5723448702480 1 5 9 8 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7))
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 8068251459840 2 3 4 5 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6))
                                    · rcases e34 G with r3_10|b3_10
                                      · rcases e43 G with r5_7|b5_7
                                        · rcases e40 G with r4_10|b4_10
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 10412447965440 2 3 4 5 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                            · rcases e51 G with r6_11|b6_11
                                              · exact Or.inl (fast9 146460122292480 2 3 9 8 10 7 6 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_2 G r2_5))
                                              · rcases e24 G with r2_8|b2_8
                                                · exact Or.inl (fast9 6087100473600 2 3 6 7 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8))
                                                · rcases e3 G with r0_5|b0_5
                                                  · rcases e18 G with r1_10|b1_10
                                                    · exact Or.inl (fast9 3661586522145 0 1 10 8 9 3 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                                    · exact Or.inr (fast10 74257384540705 0 1 10 11 6 7 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                                  · rcases e27 G with r2_11|b2_11
                                                    · exact Or.inl (fast9 167569278378240 2 3 6 7 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                                                    · exact Or.inr (fast10 88541885957665 0 1 6 7 11 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_2 G b2_11) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 130032433695265 0 1 8 9 4 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                        · rcases e1 G with r0_3|b0_3
                                          · exact Or.inl (fast9 6895438958625 0 1 5 9 8 10 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 443325720865 0 1 7 5 4 9 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 76593091340065 0 1 7 11 10 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 95220556890145 0 1 6 7 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 10112622485760 2 8 9 5 4 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_10 (r10_2 G r2_10))
                              · exact Or.inr (fast10 88550471567905 0 1 6 7 11 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 111631628509440 2 3 6 7 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                            · exact Or.inr (fast10 88468861000225 0 1 6 7 11 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e27 G with r2_11|b2_11
                        · rcases e18 G with r1_10|b1_10
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 150634252953360 1 5 4 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 150993872578320 1 5 4 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_1 G r1_10))
                              · rcases e34 G with r3_10|b3_10
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 4834390667280 1 5 4 10 8 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_1 G r1_7))
                                  · rcases e28 G with r3_4|b3_4
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 8068249174800 1 5 2 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                                      · rcases e46 G with r5_10|b5_10
                                        · rcases e8 G with r0_10|b0_10
                                          · rcases e32 G with r3_8|b3_8
                                            · rcases e17 G with r1_9|b1_9
                                              · exact Or.inl (fast9 150839258072865 0 1 9 3 4 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_0 G r0_10))
                                              · rcases e49 G with r6_9|b6_9
                                                · exact Or.inl (fast9 10411104556065 0 1 5 2 3 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                · rcases e53 G with r7_9|b7_9
                                                  · exact Or.inl (fast9 10404561441825 0 1 5 2 3 8 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_0 G r0_10))
                                                  · rcases e48 G with r6_8|b6_8
                                                    · exact Or.inl (fast9 9923642545185 0 1 5 2 3 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
                                                    · rcases e58 G with r9_10|b9_10
                                                      · rcases e52 G with r7_8|b7_8
                                                        · exact Or.inl (fast9 9931947267105 0 1 5 2 3 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_0 G r0_10))
                                                        · rcases e24 G with r2_8|b2_8
                                                          · exact Or.inl (fast9 151066887877665 0 1 5 2 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                          · rcases e1 G with r0_3|b0_3
                                                            · exact Or.inl (fast9 94560016438305 0 1 5 2 11 10 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                                            · exact Or.inr (fast10 516526811425 0 1 6 7 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 95083119050785 0 1 6 7 11 10 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_8 (b8_0 G b0_8))
                                            · exact Or.inr (fast10 516526807585 0 1 6 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 186325404024865 0 1 6 7 4 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 444970840705 0 2 3 4 5 9 8 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8) b1_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 131955975035425 0 1 8 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 74330155712545 0 1 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 158619707771425 0 1 8 9 5 4 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_0 G b0_2))
                      · exact Or.inr (fast10 148724421885985 0 1 8 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · rcases e20 G with r2_4|b2_4
                  · rcases e43 G with r5_7|b5_7
                    · rcases e18 G with r1_10|b1_10
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 10267238875920 1 5 2 3 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_1 G r1_10))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 10310188749840 1 5 4 2 3 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_1 G r1_10))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 8068249174800 1 5 2 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                              · rcases e41 G with r4_11|b4_11
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 9240893740065 0 1 5 2 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 150920858392080 1 5 8 9 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_1 G r1_10))
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 80779747218960 1 5 4 11 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                                      · exact Or.inr (fast10 428041668385 0 1 8 5 4 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 105842892708385 0 1 8 9 4 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 113951195594785 0 1 8 6 7 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 113976956433025 0 2 3 6 7 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10) b1_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 289782733345 0 1 8 9 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 176212173747745 0 1 8 9 4 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
          · rcases e22 G with r2_6|b2_6
            · rcases e46 G with r5_10|b5_10
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 94560553289505 0 1 5 3 11 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e11 G with r1_3|b1_3
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 8351110935585 0 1 3 2 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 6628553794320 1 3 2 6 7 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 57176594326800 1 3 11 10 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5))
                          · rcases e59 G with r9_11|b9_11
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 8836730602785 0 1 5 3 2 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 129743791334160 1 3 2 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 94845772769040 1 3 8 9 11 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) (r5_1 G r1_5))
                                      · rcases e1 G with r0_3|b0_3
                                        · rcases e25 G with r2_9|b2_9
                                          · rcases e15 G with r1_7|b1_7
                                            · exact Or.inl (fast9 9239347107105 0 1 7 6 2 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_0 G r0_3))
                                            · rcases e14 G with r1_6|b1_6
                                              · exact Or.inl (fast9 148803487306785 0 1 6 2 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                              · rcases e43 G with r5_7|b5_7
                                                · exact Or.inl (fast9 516556887585 0 1 5 7 6 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                                · rcases e58 G with r9_10|b9_10
                                                  · rcases e40 G with r4_10|b4_10
                                                    · exact Or.inl (fast9 6012957660705 0 1 5 4 10 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_2 G r2_10) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                                    · exact Or.inr (fast10 185969491312705 0 9 8 1 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_1 G b1_8) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                                  · exact Or.inr (fast10 132604486746145 0 1 6 4 5 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 176212180141345 0 1 8 9 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 132375263585040 1 3 2 6 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_1 G r1_5))
                                          · exact Or.inr (fast10 105567419345185 0 1 8 6 7 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 175937301018145 0 1 8 4 5 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 175937302250785 0 1 8 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 88250431048225 0 1 8 9 11 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                        · exact Or.inr (fast10 167141342213665 0 1 8 4 5 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e40 G with r4_10|b4_10
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 8836730602785 0 1 5 3 2 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 5723202658560 2 3 9 8 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6))
                          · exact Or.inr (fast10 663158797345 0 1 3 2 5 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 148436659090465 0 1 3 2 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 141221114033185 0 1 3 2 5 4 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_9 b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 148724422869025 0 1 8 9 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 176212180010785 0 1 8 9 4 5 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 141027231242785 0 1 8 9 4 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · rcases e49 G with r6_9|b6_9
      · rcases e35 G with r3_11|b3_11
        · rcases e42 G with r5_6|b5_6
          · rcases e21 G with r2_5|b2_5
            · rcases e32 G with r3_8|b3_8
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 10412446982400 2 3 5 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 509359445025 0 1 5 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150976760669985 0 1 5 6 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 167568237338880 2 3 4 5 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 76375660704000 2 5 3 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
                          · exact Or.inr (fast10 186107375740705 0 1 8 9 4 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 167415510272545 0 1 8 9 4 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
              · exact Or.inr (fast10 186180507677185 0 2 3 8 9 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e31 G with r3_7|b3_7
              · rcases e11 G with r1_3|b1_3
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 63187665035520 2 3 11 4 5 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_6 r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 76454830290465 0 1 3 11 10 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 167568235050000 1 5 3 2 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 8066018875425 0 1 5 6 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_9 (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                          · exact Or.inr (fast10 57176056375585 0 1 11 10 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 176212180010785 0 1 8 9 4 5 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 185819735667745 0 1 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 176212045825825 0 1 8 9 4 5 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 186107499446305 0 1 8 9 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 141027231242785 0 1 8 9 4 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · rcases e41 G with r4_11|b4_11
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 95137824018465 0 1 5 4 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 130038734795280 1 2 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
            · exact Or.inr (fast10 186253521724225 0 3 2 1 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e21 G with r2_5|b2_5
          · rcases e35 G with r3_11|b3_11
            · rcases e20 G with r2_4|b2_4
              · rcases e43 G with r5_7|b5_7
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 10412161655040 2 4 5 7 6 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                  · exact Or.inr (fast10 105842892708385 0 1 8 9 4 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 186107467005985 0 1 8 9 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 148723527649825 0 1 8 9 6 7 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_0 G b0_2))
            · exact Or.inr (fast10 141027231242785 0 1 8 9 4 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 123434769582625 0 1 8 9 6 7 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
  · exact Or.inr (fast10 150922835855905 0 1 8 9 4 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))

theorem b910_661 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (b3_5 : G.blue 3 5) (r1_7 : G.red 1 7) (r7_10 : G.red 7 10) (b2_4 : G.blue 2 4) (r1_8 : G.red 1 8) (r9_10 : G.red 9 10) (r2_6 : G.red 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · exact Or.inl (fast9 8836729750800 1 5 4 3 2 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_1 G r1_8))
  · rcases e41 G with r4_11|b4_11
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 131980642878480 1 7 6 2 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 95137824018465 0 1 5 4 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
        · rcases e4 G with r0_6|b0_6
          · exact Or.inl (fast9 4832794540065 0 1 7 10 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_0 G r0_6))
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 70714894018320 1 5 4 11 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7))
            · rcases e52 G with r7_8|b7_8
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 75906687371280 1 5 4 11 10 7 6 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_8 (r8_1 G r1_8))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 3888105158160 1 5 10 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                  · exact Or.inr (fast10 113610651673345 0 3 2 8 9 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 176576679719425 0 2 3 5 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
    · rcases e46 G with r5_10|b5_10
      · exact Or.inl (fast9 3888105158160 1 5 10 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
      · rcases e17 G with r1_9|b1_9
        · rcases e35 G with r3_11|b3_11
          · exact Or.inl (fast9 113903119914000 1 7 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 9316656506145 0 1 7 6 2 3 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (fast9 74295787161360 1 8 10 11 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_1 G r1_9))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 132392954123280 1 7 6 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                · exact Or.inr (fast10 141400897565185 0 2 3 5 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
        · rcases e38 G with r4_8|b4_8
          · exact Or.inl (fast9 363329709840 1 5 4 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7))
          · exact Or.inr (fast10 186040812140065 0 1 9 8 4 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_662 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (b3_5 : G.blue 3 5) (r1_7 : G.red 1 7) (r7_10 : G.red 7 10) (b2_4 : G.blue 2 4) (r1_8 : G.red 1 8) (r9_10 : G.red 9 10) (_b2_6 : G.blue 2 6) (r4_11 : G.red 4 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e30 G with r3_6|b3_6
  · exact Or.inl (fast9 76281171636240 1 5 4 11 10 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_1 G r1_7))
  · rcases e23 G with r2_7|b2_7
    · exact Or.inl (fast9 76281037420560 1 5 4 11 10 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_1 G r1_7))
    · rcases e17 G with r1_9|b1_9
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 74286297876240 1 7 10 11 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_1 G r1_9))
        · rcases e42 G with r5_6|b5_6
          · exact Or.inl (fast9 113903124414480 1 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 76456443183120 1 5 4 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
            · rcases e6 G with r0_8|b0_8
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 96797661069345 0 1 5 4 11 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 95146413944865 0 1 5 4 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 130038734795280 1 2 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
                    · exact Or.inr (fast10 185818630488865 0 1 2 7 6 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 76454715160080 1 5 4 11 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                · exact Or.inr (fast10 186032287217665 0 8 9 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e52 G with r7_8|b7_8
        · rcases e32 G with r3_8|b3_8
          · rcases e38 G with r4_8|b4_8
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 94594242220065 0 1 5 4 11 10 7 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_3 G r3_8) (r3_0 G r0_3))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 76311236378640 1 5 4 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                · exact Or.inr (fast10 225042802465 0 1 9 8 6 7 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
            · exact Or.inr (fast10 225895086625 0 1 9 8 4 5 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
          · exact Or.inr (fast10 225895209505 0 1 9 8 3 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
        · exact Or.inr (fast10 224790149665 0 1 9 8 7 6 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))

theorem b910_663 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (b3_5 : G.blue 3 5) (r1_7 : G.red 1 7) (r7_10 : G.red 7 10) (b2_4 : G.blue 2 4) (r1_8 : G.red 1 8) (r9_10 : G.red 9 10) (b2_6 : G.blue 2 6) (b4_11 : G.blue 4 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · rcases e27 G with r2_11|b2_11
    · exact Or.inl (fast9 113838110491920 1 5 4 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
    · rcases e52 G with r7_8|b7_8
      · rcases e4 G with r0_6|b0_6
        · exact Or.inl (fast9 444683538465 0 1 5 4 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
        · rcases e18 G with r1_10|b1_10
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 10411592474640 1 7 6 5 4 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10))
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 10477038159120 1 5 4 3 2 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_8 (r8_9 G) r9_10 (r10_1 G r1_10))
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 132313180749840 1 5 4 3 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7))
                · rcases e17 G with r1_9|b1_9
                  · rcases e7 G with r0_9|b0_9
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 654818168865 0 1 5 4 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 8349419853345 0 1 5 4 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e49 G with r6_9|b6_9
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 76512563822625 0 1 5 11 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 113870323863585 0 1 5 4 3 11 10 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_0 G r0_9))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 453238801680 1 5 4 3 2 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_1 G r1_8))
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 167471346827280 1 5 4 3 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                                    · exact Or.inr (fast10 53137512166945 0 1 11 8 9 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                            · rcases e10 G with r1_2|b1_2
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 132559877260065 0 1 2 3 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 167497015967760 1 5 4 3 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_1 G r1_11))
                                  · exact Or.inr (fast10 53137444936225 0 1 11 8 9 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 176510394057505 0 1 2 3 5 4 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 176512255209985 0 2 3 5 4 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 141464183460865 0 6 7 2 3 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 88184445302305 0 1 9 8 11 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 9240894001185 0 1 5 4 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
            · exact Or.inr (fast10 73670122300705 0 1 10 11 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e7 G with r0_9|b0_9
        · rcases e59 G with r9_11|b9_11
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 9416551452705 0 1 5 4 3 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_0 G r0_9))
            · rcases e17 G with r1_9|b1_9
              · rcases e45 G with r5_9|b5_9
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 8349419853345 0 1 5 4 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 9416450790945 0 1 5 4 3 2 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_10 (r10_9 G r9_10) (r9_0 G r0_9))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 132392370327585 0 1 5 4 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · exact Or.inr (fast10 185826934093825 0 8 7 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 176430084862465 0 2 3 6 7 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 176146642204705 0 1 9 8 7 6 3 2 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 176576679719425 0 2 3 5 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
        · exact Or.inr (fast10 176073350936065 0 9 8 7 6 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
  · rcases e57 G with r8_11|b8_11
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 132313180554000 1 5 2 3 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7))
      · rcases e7 G with r0_9|b0_9
        · rcases e52 G with r7_8|b7_8
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 111687134906145 0 1 7 8 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 132587052859425 0 1 5 6 7 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 132586986012705 0 1 5 4 7 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                · rcases e14 G with r1_6|b1_6
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 7238144001825 0 1 6 7 8 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 111700338573345 0 1 6 7 10 11 8 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) r3_9 (r9_0 G r0_9))
                      · rcases e17 G with r1_9|b1_9
                        · rcases e45 G with r5_9|b5_9
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 113548352159760 1 4 5 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                            · exact Or.inr (fast10 185818629240865 0 1 4 7 6 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 169614538973440 2 3 8 9 5 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_2 G b2_10))
                        · exact Or.inr (fast10 176145325184545 0 1 9 8 3 2 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_0 G b0_11))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 95194460489505 0 1 7 8 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 185818595817505 0 1 6 7 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e50 G with r6_10|b6_10
            · rcases e17 G with r1_9|b1_9
              · rcases e59 G with r9_11|b9_11
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 8350862671905 0 1 5 4 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 6142675683105 0 1 7 6 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 5031101237025 0 1 8 10 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 8351114199105 0 4 5 1 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 111670273804065 0 1 6 7 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 113548602834960 1 5 4 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 130396051210305 0 6 7 1 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 186252389712385 0 2 6 7 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 176283484326145 0 6 7 8 9 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 175944468362785 0 1 6 7 8 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 176576679719425 0 2 3 5 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 176146642208545 0 1 9 8 7 6 2 3 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_11 (b11_0 G b0_11))
            · rcases e39 G with r4_9|b4_9
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 93004034998305 0 1 7 10 11 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 185845253681665 0 2 3 4 5 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186188845822465 0 2 3 4 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e52 G with r7_8|b7_8
          · rcases e50 G with r6_10|b6_10
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 113548600554000 1 2 3 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
              · rcases e31 G with r3_7|b3_7
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 4988153851920 1 5 4 10 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_1 G r1_8))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 7178051162145 0 1 5 7 6 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 167402375696400 1 5 4 9 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 167415260401680 1 5 8 9 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
                            · exact Or.inr (fast10 186324277019425 0 1 2 3 5 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e49 G with r6_9|b6_9
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 10476502144545 0 1 5 7 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 500768662800 1 5 4 8 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                                · exact Or.inr (fast10 169475120064385 0 9 8 4 5 3 2 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 57861957056545 0 1 11 10 4 5 3 2 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 57900460767265 0 1 11 10 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 185819198931745 0 1 2 3 5 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e40 G with r4_10|b4_10
                  · rcases e48 G with r6_8|b6_8
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 6077482831905 0 1 5 4 10 6 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 4842980593680 1 5 4 10 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                        · exact Or.inr (fast10 185819449361185 0 1 2 5 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 727868269345 0 1 2 4 5 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 185818882269985 0 1 2 6 7 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e38 G with r4_8|b4_8
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 111355627057680 1 2 3 9 10 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 95058768625680 1 5 4 8 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                  · exact Or.inr (fast10 132628746748705 0 1 2 3 5 4 11 10 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 185967928698625 0 9 8 4 5 3 2 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 176073350936065 0 9 8 7 6 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
    · rcases e53 G with r7_9|b7_9
      · rcases e5 G with r0_7|b0_7
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 9240893740065 0 1 5 2 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
          · rcases e49 G with r6_9|b6_9
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 132231574083105 0 1 8 9 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 6006917824545 0 1 5 4 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                · rcases e17 G with r1_9|b1_9
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 76375661740065 0 1 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 95140236509985 0 1 2 3 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 132287509316385 0 1 2 3 9 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                          · rcases e43 G with r5_7|b5_7
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 345586090785 0 1 2 3 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 148805852873505 0 1 2 3 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 6973282075425 0 1 2 3 9 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e7 G with r0_9|b0_9
                                    · rcases e39 G with r4_9|b4_9
                                      · rcases e6 G with r0_8|b0_8
                                        · exact Or.inl (fast9 9180324840225 0 1 2 3 9 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 129787624763905 0 2 3 5 4 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                                      · exact Or.inr (fast10 176366796747265 0 2 3 5 4 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 106280984523265 0 2 3 4 5 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 9180324840225 0 1 2 3 9 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e59 G with r9_11|b9_11
                                    · rcases e39 G with r4_9|b4_9
                                      · rcases e52 G with r7_8|b7_8
                                        · exact Or.inl (fast9 113630070719265 0 1 2 3 9 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 129787876422145 0 2 3 5 4 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_0 G b0_8))
                                      · exact Or.inr (fast10 71031871517185 0 2 3 11 6 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 141400646889985 0 2 3 4 5 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 167168774198305 0 1 6 2 3 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                              · exact Or.inr (fast10 179222128924705 0 1 10 4 5 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 148805856264225 0 1 5 4 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 8068250468385 0 1 5 4 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 148436659094305 0 1 2 3 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e4 G with r0_6|b0_6
                            · rcases e55 G with r7_11|b7_11
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 76417014461985 0 1 7 11 10 2 3 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_0 G r0_6))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 130041023311905 0 1 3 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 151075479173665 0 1 3 5 4 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 4834139861025 0 1 5 10 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 176511714280225 0 1 2 3 7 6 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e48 G with r6_8|b6_8
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 8131245545505 0 1 7 6 8 9 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e35 G with r3_11|b3_11
                                          · exact Or.inl (fast9 148868733898785 0 1 7 6 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 6971604375585 0 1 7 6 9 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 93022133428480 2 3 5 10 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8))
                                      · exact Or.inr (fast10 176366792557345 0 1 2 3 4 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 113251116950305 0 1 2 6 7 11 10 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 149159925859105 0 1 2 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e37 G with r4_7|b4_7
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 95147603984400 1 5 4 7 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_1 G r1_8))
                                  · exact Or.inr (fast10 151075642753825 0 1 2 3 4 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                · exact Or.inr (fast10 113252287136545 0 1 2 3 5 11 10 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 141182454022945 0 1 2 3 4 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 175962785727265 0 1 2 3 5 4 6 7 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 94781347174945 0 1 9 8 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · rcases e10 G with r1_2|b1_2
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 6895311532560 1 2 3 9 8 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5))
                · exact Or.inr (fast10 176512003551745 0 2 3 5 4 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 176510394057505 0 1 2 3 5 4 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
        · rcases e39 G with r4_9|b4_9
          · rcases e46 G with r5_10|b5_10
            · rcases e49 G with r6_9|b6_9
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 132218691474960 1 5 4 9 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7))
                · rcases e7 G with r0_9|b0_9
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 95177355558945 0 1 7 6 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 7237900173345 0 1 7 6 8 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 95176483160865 0 1 2 3 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                          · rcases e17 G with r1_9|b1_9
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 7973162791440 1 2 3 9 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_1 G r1_4))
                              · exact Or.inr (fast10 123182501811745 0 1 4 5 3 2 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 176145291638305 0 1 9 8 6 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 123182503052065 0 1 2 3 5 4 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 141463931802625 0 7 6 2 3 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 106135776735745 0 2 3 5 4 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
            · rcases e10 G with r1_2|b1_2
              · rcases e48 G with r6_8|b6_8
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 167432152953360 1 2 3 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                  · exact Or.inr (fast10 57177445787425 0 1 11 10 5 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 129779572683265 0 2 3 4 5 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 129745213211425 0 1 2 3 5 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 176510864937985 0 7 6 2 3 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 176512255209985 0 2 3 5 4 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
end WildCycles.Offset
