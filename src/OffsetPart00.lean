import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_0 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (r3_8 : G.red 3 8) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (r7_9 : G.red 7 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e1 G with r0_3|b0_3
  · exact Or.inl (fast9 517094019105 0 1 5 4 6 7 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
  · rcases e12 G with r1_4|b1_4
    · exact Or.inl (fast9 443791149345 0 1 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
    · rcases e24 G with r2_8|b2_8
      · exact Or.inl (fast9 517093984545 0 1 5 4 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
      · rcases e45 G with r5_9|b5_9
        · rcases e43 G with r5_7|b5_7
          · rcases e50 G with r6_10|b6_10
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 148710393645345 0 1 5 9 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 129742459406625 0 1 5 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e46 G with r5_10|b5_10
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 3742262921505 0 1 10 5 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 443794098465 0 1 5 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 169351973078800 1 4 5 6 7 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 362546737665 0 2 3 8 9 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                    · exact Or.inr (fast10 111087622227745 0 1 4 5 10 11 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · rcases e41 G with r4_11|b4_11
              · rcases e46 G with r5_10|b5_10
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 131942556502305 0 1 5 7 6 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 158692070142465 0 2 3 8 9 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 276324387105 0 1 5 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 185845248378145 0 1 4 3 2 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 5533902022945 0 1 4 5 10 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 75902642006305 0 1 4 11 10 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 516843350305 0 1 4 5 7 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 379941267745 0 1 4 5 9 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))

theorem b910_1 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (r3_8 : G.red 3 8) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (b7_9 : G.blue 7 9) (r7_10 : G.red 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · exact Or.inl (fast9 148435767658785 0 1 5 4 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
  · rcases e58 G with r9_10|b9_10
    · rcases e2 G with r0_4|b0_4
      · exact Or.inl (fast9 6959860888065 0 2 3 8 9 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 5787058970640 1 3 8 9 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
        · rcases e50 G with r6_10|b6_10
          · rcases e56 G with r8_10|b8_10
            · exact Or.inl (fast9 6627221866785 0 1 5 4 6 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 5941016693025 0 1 5 7 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 94590222349345 0 1 3 2 11 10 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
          · rcases e38 G with r4_8|b4_8
            · rcases e45 G with r5_9|b5_9
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 31225973025 0 1 5 7 6 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 94560275018785 0 1 3 2 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 95107883349025 0 1 3 2 11 10 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 94598920287265 0 1 3 2 11 10 6 7 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_0 G b0_4))
    · rcases e28 G with r3_4|b3_4
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 57176047978785 0 1 11 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
        · rcases e1 G with r0_3|b0_3
          · rcases e56 G with r8_10|b8_10
            · exact Or.inl (fast9 7732639076385 0 1 5 4 6 7 10 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_0 G r0_3))
            · rcases e4 G with r0_6|b0_6
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 113612773405185 0 2 3 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 75868034076705 0 1 5 11 10 7 6 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_0 G r0_3))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e57 G with r8_11|b8_11
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 94577193726465 0 2 3 8 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 111081863285025 0 1 6 7 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 148868995612705 0 1 6 7 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                      · rcases e31 G with r3_7|b3_7
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 94559882479905 0 1 5 4 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167127750561825 0 1 5 4 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 5499323185185 0 1 5 4 10 7 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_6 (r6_0 G r0_6))
                                · rcases e15 G with r1_7|b1_7
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 298369181985 0 1 5 9 8 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 369521621025 0 1 5 4 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 6599086463265 0 1 5 4 3 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 36057676065 0 1 5 4 6 7 3 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 74193821835520 2 3 10 11 4 5 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_2 G b2_8))
                                  · exact Or.inr (fast10 183988691402785 0 1 7 6 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_0 G b0_11))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 7698279336225 0 1 5 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 371669102625 0 1 5 4 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 74185264472320 2 3 10 11 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 5499289635105 0 1 5 4 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 183988691411200 2 3 7 6 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_2 G b2_11))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 7698885518145 0 3 2 1 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 8059657531905 0 2 3 8 9 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 176430085845520 1 2 3 6 7 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_1 G b1_11))
                      · exact Or.inr (fast10 184053367578880 2 3 6 7 8 9 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_2 G b2_11))
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 7698279336225 0 1 5 4 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 59956032197665 0 1 11 2 3 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
          · rcases e14 G with r1_6|b1_6
            · rcases e42 G with r5_6|b5_6
              · rcases e56 G with r8_10|b8_10
                · exact Or.inl (fast9 6628547004705 0 1 5 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e37 G with r4_7|b4_7
                  · rcases e22 G with r2_6|b2_6
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 223480273185 0 1 9 8 3 4 5 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_0 G r0_2))
                      · exact Or.inr (fast10 148667407313185 0 1 9 6 7 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 57610409650465 0 1 11 10 8 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e3 G with r0_5|b0_5
                      · rcases e20 G with r2_4|b2_4
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 113612775501840 1 5 3 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 111081863285025 0 1 6 7 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 223482435105 0 1 9 8 3 2 4 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_5 G r5_6) (r5_0 G r0_5))
                              · exact Or.inr (fast10 148667407313185 0 1 9 6 7 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 57610275957025 0 1 11 10 8 9 7 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 57610672341025 0 1 11 10 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 57610285391905 0 1 11 10 8 9 7 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 111051798972705 0 1 6 7 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · rcases e16 G with r1_8|b1_8
                  · rcases e24 G with r2_8|b2_8
                    · rcases e56 G with r8_10|b8_10
                      · exact Or.inl (fast9 7732639041825 0 1 5 4 6 7 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e2 G with r0_4|b0_4
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 225352177185 0 1 9 8 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                            · exact Or.inr (fast10 148667407313185 0 1 9 6 7 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 57610419699745 0 1 11 10 8 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 57610661308705 0 1 11 10 8 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 52812903131425 0 1 11 4 5 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 140751537678625 0 1 8 7 6 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 148868985563425 0 1 6 7 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
      · rcases e44 G with r5_8|b5_8
        · rcases e42 G with r5_6|b5_6
          · rcases e3 G with r0_5|b0_5
            · rcases e56 G with r8_10|b8_10
              · exact Or.inl (fast9 6628547004705 0 1 5 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e12 G with r1_4|b1_4
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 111567204122640 1 4 6 7 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 31480580385 0 1 4 6 7 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 186334308409600 2 3 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                · rcases e5 G with r0_7|b0_7
                  · rcases e14 G with r1_6|b1_6
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 129743784544545 0 1 5 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 113612776538145 0 1 5 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 442437503265 0 1 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 186197406327040 2 3 4 5 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11))
                        · exact Or.inr (fast10 113286641304865 0 1 4 3 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 95140404409360 1 4 3 2 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6))
                  · exact Or.inr (fast10 113905217258785 0 1 4 3 2 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 30943840545 0 1 7 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 111326368728865 0 1 7 9 10 11 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 186398984577280 2 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
        · exact Or.inr (fast10 186390428197120 2 3 4 5 8 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_2 G b2_11))

theorem b910_2 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (r3_8 : G.red 3 8) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (b7_9 : G.blue 7 9) (b7_10 : G.blue 7 10) (r4_11 : G.red 4 11) (b8_10 : G.blue 8 10) (b9_11 : G.blue 9 11) (r1_3 : G.red 1 3) (b9_10 : G.blue 9 10) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · exact Or.inl (fast9 94560268323105 0 1 5 4 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
  · rcases e46 G with r5_10|b5_10
    · exact Or.inl (fast9 92361245198625 0 1 5 10 11 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
    · rcases e1 G with r0_3|b0_3
      · rcases e45 G with r5_9|b5_9
        · exact Or.inl (fast9 516275147265 0 2 7 6 4 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
        · rcases e9 G with r0_11|b0_11
          · rcases e35 G with r3_11|b3_11
            · exact Or.inl (fast9 158331372341025 0 1 5 4 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 158330521146465 0 6 7 2 3 1 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_11 (r11_0 G r0_11))
              · rcases e10 G with r1_2|b1_2
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 158344287896865 0 1 8 3 2 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 289500833040 1 3 8 9 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                    · exact Or.inr (fast10 132231741859105 0 1 8 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 97201988584225 0 1 2 3 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
          · rcases e12 G with r1_4|b1_4
            · rcases e30 G with r3_6|b3_6
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 23743195425 0 1 5 4 8 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 654246639120 1 5 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                  · exact Or.inr (fast10 186051411116065 0 1 9 5 4 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e10 G with r1_2|b1_2
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 654246639120 1 5 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 36057683745 0 1 5 4 6 7 2 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_3 G r3_8) (r3_0 G r0_3))
                      · exact Or.inr (fast10 186059140917025 0 1 9 7 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186042246264865 0 1 9 8 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186398980195105 0 1 2 3 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186197406318625 0 1 4 5 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e17 G with r1_9|b1_9
        · exact Or.inl (fast9 654246639120 1 5 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
        · rcases e20 G with r2_4|b2_4
          · rcases e27 G with r2_11|b2_11
            · rcases e47 G with r5_11|b5_11
              · rcases e2 G with r0_4|b0_4
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 141098272373025 0 1 3 8 9 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 75868319319585 0 1 5 11 10 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e37 G with r4_7|b4_7
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 92360990602785 0 1 3 10 11 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 105583236909345 0 1 6 4 5 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 132174732896545 0 1 9 6 7 8 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 9003984070945 0 1 9 5 4 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 9231016175905 0 1 6 7 8 9 5 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                · rcases e30 G with r3_6|b3_6
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 131941469075745 0 1 3 6 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 140738904406305 0 1 3 6 7 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
                      · exact Or.inr (fast10 4834113233665 0 3 2 10 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 132376321204225 0 3 6 7 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
              · rcases e28 G with r3_4|b3_4
                · rcases e21 G with r2_5|b2_5
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150634536317985 0 1 3 2 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 289500833040 1 3 8 9 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                      · rcases e12 G with r1_4|b1_4
                        · rcases e42 G with r5_6|b5_6
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 19451427105 0 1 3 8 4 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                            · exact Or.inr (fast10 169558137045025 0 1 9 6 7 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169622879871745 0 3 2 9 8 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 6049298098465 0 1 4 5 10 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 129949948225825 0 1 9 6 7 10 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 129949948813345 0 1 9 6 7 10 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
            · exact Or.inr (fast10 148667407313185 0 1 9 6 7 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 6804645390625 0 1 9 6 7 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))

theorem b910_3 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (r3_8 : G.red 3 8) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (b7_9 : G.blue 7 9) (b7_10 : G.blue 7 10) (r4_11 : G.red 4 11) (b8_10 : G.blue 8 10) (b9_11 : G.blue 9 11) (r1_3 : G.red 1 3) (_b9_10 : G.blue 9 10) (b2_7 : G.blue 2 7) (r3_11 : G.red 3 11) (r0_5 : G.red 0 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · exact Or.inl (fast9 129742459406625 0 1 5 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
  · rcases e55 G with r7_11|b7_11
    · exact Or.inl (fast9 123147000252705 0 1 5 4 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
    · rcases e44 G with r5_8|b5_8
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 70948571396385 0 1 3 11 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
        · rcases e19 G with r1_11|b1_11
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 52800589873185 0 1 11 3 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e16 G with r1_8|b1_8
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 131958580853025 0 1 3 8 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 123506083137825 0 1 5 8 9 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 73697350486305 0 1 10 11 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e29 G with r3_5|b3_5
                      · rcases e30 G with r3_6|b3_6
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 53429484797985 0 1 11 3 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 123146463512865 0 1 5 7 6 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 113262587119905 0 1 8 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 123158292433185 0 1 8 5 4 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e12 G with r1_4|b1_4
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 52793861114145 0 1 11 8 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 144763600782625 0 1 10 3 2 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 9523289093665 0 1 4 5 7 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 3988035884065 0 1 10 2 3 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 123146463512865 0 1 5 7 6 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 123158292433185 0 1 8 5 4 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 74258457847585 0 1 10 11 6 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                      · exact Or.inr (fast10 3851132818465 0 1 10 2 3 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · rcases e30 G with r3_6|b3_6
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 92359097747745 0 1 5 10 11 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 131958580853025 0 1 3 8 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 360898267425 0 1 5 8 9 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e34 G with r3_10|b3_10
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 57200533327905 0 1 11 10 3 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                              · exact Or.inr (fast10 7986934515745 0 1 8 9 4 5 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_2 G b2_10) b2_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 7987035212065 0 1 8 9 4 5 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 132367754766625 0 1 8 7 6 9 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 132367764815905 0 1 8 7 6 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 167416332051745 0 1 8 9 2 3 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
          · rcases e1 G with r0_3|b0_3
            · rcases e2 G with r0_4|b0_4
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 131958580853025 0 1 3 8 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                · rcases e5 G with r0_7|b0_7
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 105779005181985 0 1 9 8 3 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 73695606362145 0 1 10 11 3 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_5 G r5_8) r5_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 363335135265 0 1 3 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 105555670029345 0 1 5 2 3 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 653427765345 0 7 6 4 5 1 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_3 r3_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 57863502890785 0 1 11 10 6 7 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) b2_5 (b5_4 G) b4_9 (b9_0 G b0_9))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 653427765345 0 7 6 4 5 1 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_3 r3_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e40 G with r4_10|b4_10
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 76381708234785 0 1 3 11 10 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                · exact Or.inr (fast10 57863536444705 0 1 11 10 2 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 62299665006625 0 1 11 7 6 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 9523641386785 0 1 4 5 6 7 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 185957175608080 1 9 2 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 360898267425 0 1 5 8 9 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 92359097747745 0 1 5 10 11 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e29 G with r3_5|b3_5
                          · rcases e28 G with r3_4|b3_4
                            · rcases e33 G with r3_9|b3_9
                              · rcases e38 G with r4_8|b4_8
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 74109670674465 0 1 10 11 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 443264028705 0 1 7 6 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e31 G with r3_7|b3_7
                                      · exact Or.inl (fast9 19163089185 0 1 5 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 57658331011105 0 1 11 10 5 4 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_0 G b0_7))
                                · exact Or.inr (fast10 61871846981665 0 1 11 9 8 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 57658331007265 0 1 11 10 5 4 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_0 G b0_7))
                            · exact Or.inr (fast10 57727196292385 0 1 11 10 2 3 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 b4_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 57795772179745 0 1 11 10 2 3 5 4 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_0 G b0_7))
                    · exact Or.inr (fast10 59672816027425 0 1 11 9 8 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e29 G with r3_5|b3_5
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 123146463512865 0 1 5 7 6 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 59672255660065 0 1 11 9 8 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 53190042748705 0 1 11 7 6 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 59954606156065 0 1 11 7 6 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
      · rcases e28 G with r3_4|b3_4
        · rcases e18 G with r1_10|b1_10
          · rcases e20 G with r2_4|b2_4
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 74320114447905 0 1 10 11 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 75866429731425 0 2 3 11 10 1 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 74174085749025 0 1 10 11 3 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
                  · exact Or.inr (fast10 95276392579105 0 1 6 7 11 10 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_0 G b0_9))
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 73669017096225 0 1 10 11 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · exact Or.inr (fast10 113628537299200 2 3 7 6 9 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4))
          · rcases e2 G with r0_4|b0_4
            · rcases e7 G with r0_9|b0_9
              · rcases e20 G with r2_4|b2_4
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 93011815329825 0 1 5 10 11 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 653996224545 0 1 5 7 6 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 653707802145 0 1 7 6 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 111703511757825 0 5 4 2 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 652873004625 0 6 4 5 1 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150783423627345 0 9 8 3 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) (r3_1 G r1_3) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 654532964385 0 1 5 4 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 169905959748385 0 1 2 3 7 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 132375996573985 0 1 7 5 8 9 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e21 G with r2_5|b2_5
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 123798142989345 0 1 3 2 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                          · rcases e37 G with r4_7|b4_7
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 654563423265 0 1 3 2 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e39 G with r4_9|b4_9
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 132302172993825 0 1 3 8 9 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 620458693665 0 1 5 2 3 6 7 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 74103117617185 0 1 10 11 8 9 7 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_6 (b6_0 G b0_6))
                                · exact Or.inr (fast10 144480993083425 0 1 10 5 4 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 74321631772705 0 1 10 11 7 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                        · exact Or.inr (fast10 74039237281825 0 1 10 11 9 8 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) b2_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 151068935913505 0 1 4 5 8 9 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 654532964385 0 1 5 4 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 113628537299200 2 3 7 6 9 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4))
              · rcases e12 G with r1_4|b1_4
                · rcases e40 G with r4_10|b4_10
                  · rcases e30 G with r3_6|b3_6
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 75868577083425 0 1 3 11 10 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 141098272373025 0 1 3 8 9 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 123146184709665 0 1 7 6 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 148435479443745 0 1 3 6 7 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 113249757971745 0 1 6 3 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 167844157653025 0 1 6 7 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 129743496513825 0 1 6 7 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e1 G with r0_3|b0_3
                              · rcases e31 G with r3_7|b3_7
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 131942814461985 0 1 3 6 7 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 113976679597345 0 1 6 7 2 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 132668368901665 0 1 6 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 141245423855905 0 1 6 7 5 8 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 74394747995425 0 1 10 11 2 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e27 G with r2_11|b2_11
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 141098272373025 0 1 3 8 9 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 123368650593825 0 1 9 8 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 113249852347425 0 1 5 2 3 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                                · exact Or.inr (fast10 4025550399265 0 1 10 7 6 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 111276059564065 0 1 9 8 10 11 7 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 74395393484065 0 1 10 11 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 4024460334625 0 1 10 6 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e19 G with r1_11|b1_11
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 70370764077345 0 1 3 11 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 87963483793185 0 1 5 4 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 87962946922785 0 1 5 4 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 123158297855265 0 1 8 3 2 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 r6_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 130444754747425 0 1 8 5 4 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 144545670234145 0 1 10 4 5 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 60100643848225 0 1 11 7 6 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e29 G with r3_5|b3_5
                        · rcases e31 G with r3_7|b3_7
                          · rcases e19 G with r1_11|b1_11
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 52778009839905 0 1 11 3 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                              · exact Or.inr (fast10 4026654787105 0 1 10 4 5 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 60100643848225 0 1 11 7 6 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 76520118165760 2 3 7 11 10 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
                        · exact Or.inr (fast10 3988285318945 0 1 10 4 5 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 3326323501345 0 1 10 4 5 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 167836169469985 0 1 4 5 8 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
            · exact Or.inr (fast10 109368466604065 0 1 10 6 7 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 167562365313280 2 3 4 5 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7))

theorem b910_4 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (r3_8 : G.red 3 8) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (b7_9 : G.blue 7 9) (b7_10 : G.blue 7 10) (r4_11 : G.red 4 11) (b8_10 : G.blue 8 10) (b9_11 : G.blue 9 11) (r1_3 : G.red 1 3) (b9_10 : G.blue 9 10) (b2_7 : G.blue 2 7) (r3_11 : G.red 3 11) (b0_5 : G.blue 0 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · rcases e20 G with r2_4|b2_4
    · rcases e5 G with r0_7|b0_7
      · exact Or.inl (fast9 73669829678625 0 1 10 11 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
      · rcases e38 G with r4_8|b4_8
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 74320114570785 0 1 10 11 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 123441658628385 0 1 5 9 8 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 73697428146465 0 1 10 11 6 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e28 G with r3_4|b3_4
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 73693057734945 0 1 10 11 3 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 73669007661345 0 1 10 11 3 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                    · exact Or.inr (fast10 132668689761025 0 5 2 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 151322018137345 0 5 4 3 2 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
        · rcases e30 G with r3_6|b3_6
          · rcases e15 G with r1_7|b1_7
            · rcases e29 G with r3_5|b3_5
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 131941482653985 0 1 5 4 6 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 105553996568865 0 1 7 6 3 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 22355142945 0 1 7 6 8 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 129743245039905 0 1 7 6 3 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                        · exact Or.inr (fast10 113613161597185 0 5 4 8 9 11 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 132167424608545 0 1 9 8 4 5 11 10 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 130316441493760 2 3 5 4 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (fast10 113628538273825 0 1 7 6 9 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
          · rcases e15 G with r1_7|b1_7
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 150633685743120 1 7 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
              · exact Or.inr (fast10 113628789940480 2 3 6 7 9 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
            · exact Or.inr (fast10 516313142305 0 1 7 2 3 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
    · rcases e31 G with r3_7|b3_7
      · exact Or.inl (fast9 73669259135265 0 1 10 11 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
      · rcases e19 G with r1_11|b1_11
        · rcases e8 G with r0_10|b0_10
          · rcases e17 G with r1_9|b1_9
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 123368646281505 0 1 9 8 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 113628537299200 2 3 7 6 9 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4))
            · exact Or.inr (fast10 5722518157345 0 1 9 8 10 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 11585257165825 0 5 4 2 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 53053141645345 0 1 11 9 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
  · rcases e28 G with r3_4|b3_4
    · rcases e20 G with r2_4|b2_4
      · rcases e29 G with r3_5|b3_5
        · rcases e38 G with r4_8|b4_8
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 129742459406625 0 1 5 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e39 G with r4_9|b4_9
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 151066888323105 0 1 5 3 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e21 G with r2_5|b2_5
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 28323566625 0 1 5 2 3 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 132302172993825 0 1 3 8 9 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 28071908385 0 1 5 2 3 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_4 G r4_8) r4_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 652939318305 0 1 5 2 3 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 18911430945 0 1 5 8 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_4 G r4_8) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 52778261498145 0 1 11 3 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 57764753704225 0 1 11 10 2 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                            · exact Or.inr (fast10 74038693107745 0 1 10 11 9 8 7 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_6 (b6_0 G b0_6))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 53210358696225 0 1 11 3 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                          · exact Or.inr (fast10 59672256643105 0 1 11 9 8 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                  · rcases e31 G with r3_7|b3_7
                    · rcases e19 G with r1_11|b1_11
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 507964307745 0 1 3 7 6 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
                        · exact Or.inr (fast10 74038921660705 0 1 10 11 9 8 6 7 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) b2_5 (b5_0 G b0_5))
                      · exact Or.inr (fast10 57610671753505 0 1 11 10 8 9 6 7 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_5 (b5_0 G b0_5))
                    · exact Or.inr (fast10 3661302368545 0 1 10 8 9 6 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_0 G b0_5))
              · rcases e34 G with r3_10|b3_10
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 148455548021025 0 1 5 4 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · exact Or.inr (fast10 74218774005025 0 1 10 11 2 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 3850029843745 0 1 10 3 2 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 74047226970145 0 1 10 11 9 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 3661302372385 0 1 10 8 9 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_0 G b0_5))
      · exact Or.inr (fast10 3661302925345 0 1 10 8 9 6 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 3660933859105 0 1 10 8 9 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))

theorem b910_5 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (r3_8 : G.red 3 8) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (b7_9 : G.blue 7 9) (_b7_10 : G.blue 7 10) (r4_11 : G.red 4 11) (b8_10 : G.blue 8 10) (b9_11 : G.blue 9 11) (r1_3 : G.red 1 3) (_b9_10 : G.blue 9 10) (b2_7 : G.blue 2 7) (b3_11 : G.blue 3 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e21 G with r2_5|b2_5
    · rcases e39 G with r4_9|b4_9
      · exact Or.inl (fast9 506960827425 0 1 5 2 3 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
      · rcases e44 G with r5_8|b5_8
        · rcases e8 G with r0_10|b0_10
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 150633199383585 0 1 3 2 5 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
            · exact Or.inr (fast10 57611240546560 2 3 11 10 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
          · rcases e16 G with r1_8|b1_8
            · rcases e14 G with r1_6|b1_6
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 123147606438945 0 1 3 2 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 131941551977505 0 1 3 2 5 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 223497180705 0 1 9 8 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                    · rcases e43 G with r5_7|b5_7
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 14905066785 0 1 8 3 2 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e29 G with r3_5|b3_5
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 129742528853025 0 1 3 2 5 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
                            · exact Or.inr (fast10 132148637623585 0 1 9 7 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 11203578717985 0 1 9 4 5 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 169532565260065 0 1 9 4 5 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 134729953207585 0 1 6 7 2 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 169614248019745 0 1 8 9 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 57748677402880 2 3 11 10 8 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
    · rcases e39 G with r4_9|b4_9
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 360935993985 0 2 3 8 9 4 5 1 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_6 (r6_0 G r0_6))
        · rcases e8 G with r0_10|b0_10
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 150783423627345 0 9 8 3 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) (r3_1 G r1_3) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
            · exact Or.inr (fast10 132668368905505 0 1 6 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 134729953207585 0 1 6 7 2 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
      · exact Or.inr (fast10 57747574432000 2 3 11 10 8 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
  · rcases e18 G with r1_10|b1_10
    · rcases e44 G with r5_8|b5_8
      · exact Or.inl (fast9 73697350486305 0 1 10 11 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 74109661055265 0 1 10 11 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
        · exact Or.inr (fast10 57748677402880 2 3 11 10 8 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
    · exact Or.inr (fast10 109215012124705 0 1 10 8 9 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_6 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (r3_8 : G.red 3 8) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (b7_9 : G.blue 7 9) (b7_10 : G.blue 7 10) (r4_11 : G.red 4 11) (b8_10 : G.blue 8 10) (b9_11 : G.blue 9 11) (b1_3 : G.blue 1 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e22 G with r2_6|b2_6
    · rcases e58 G with r9_10|b9_10
      · exact Or.inl (fast9 130103300862465 0 2 3 8 9 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
      · rcases e9 G with r0_11|b0_11
        · rcases e17 G with r1_9|b1_9
          · exact Or.inl (fast9 158553130685985 0 1 9 8 3 2 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
          · rcases e27 G with r2_11|b2_11
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 158763507532545 0 6 2 3 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 369521621025 0 1 5 4 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
                · rcases e23 G with r2_7|b2_7
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 167125854746145 0 1 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 158356290950145 0 6 7 2 3 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_0 G r0_11))
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 158331372341025 0 1 5 4 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 40352646945 0 1 5 4 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_0 G r0_8))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 167127465330465 0 1 5 4 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 111574670390305 0 1 3 2 10 11 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) b5_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 526542779425 0 1 3 2 4 5 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 4914895532065 0 1 3 10 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 167127465330465 0 1 5 4 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 92361245198625 0 1 5 10 11 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                          · exact Or.inr (fast10 6050156065825 0 1 3 2 10 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 111089367090945 0 6 4 5 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                      · exact Or.inr (fast10 151158521869345 0 1 3 2 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e8 G with r0_10|b0_10
                        · rcases e6 G with r0_8|b0_8
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 105591858300705 0 1 5 4 6 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                            · exact Or.inr (fast10 113938059043600 1 3 2 7 6 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_1 G b1_9))
                          · exact Or.inr (fast10 151158521869345 0 1 3 2 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                        · exact Or.inr (fast10 11477605430305 0 1 3 2 7 6 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 9278582305825 0 1 3 2 7 6 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 b9_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · rcases e43 G with r5_7|b5_7
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 158339966710785 0 8 3 2 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                · exact Or.inr (fast10 95221438231585 0 1 3 2 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 652922353185 0 1 5 4 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                · exact Or.inr (fast10 95277558019105 0 1 3 2 11 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_0 G b0_9))
        · rcases e43 G with r5_7|b5_7
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast9 369521621025 0 1 5 4 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
            · rcases e23 G with r2_7|b2_7
              · rcases e29 G with r3_5|b3_5
                · rcases e20 G with r2_4|b2_4
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 223496067105 0 1 9 8 3 5 4 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_0 G r0_6))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 652922353185 0 1 5 4 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 129742526760225 0 1 5 3 2 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 140767707555105 0 1 5 4 2 3 8 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 r8_11 (r11_6 G r6_11) (r6_0 G r0_6))
                            · exact Or.inr (fast10 182009557169185 0 1 3 2 10 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 181928523215905 0 1 3 2 10 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 186232047219745 0 1 3 2 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186232051413025 0 1 3 5 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186334304023585 0 1 3 2 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e20 G with r2_4|b2_4
            · rcases e26 G with r2_10|b2_10
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 129742526760225 0 1 5 3 2 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
                · exact Or.inr (fast10 186334308216865 0 1 3 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 369521621025 0 1 5 4 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 87986854459425 0 1 5 4 11 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
                  · exact Or.inr (fast10 182009557169185 0 1 3 2 10 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 176542355633185 0 1 3 2 4 5 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_9 b9_11 (b11_0 G b0_11))
    · rcases e7 G with r0_9|b0_9
      · rcases e9 G with r0_11|b0_11
        · rcases e47 G with r5_11|b5_11
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 654532964385 0 1 5 4 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e8 G with r0_10|b0_10
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 158481726850305 0 9 8 3 2 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                · rcases e46 G with r5_10|b5_10
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 93011932741665 0 1 5 10 11 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 70811129317665 0 1 5 11 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 150783423628545 0 9 8 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 130314486227200 2 3 7 6 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
                        · exact Or.inr (fast10 113630493548800 2 3 5 4 9 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e12 G with r1_4|b1_4
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 71021582710305 0 1 5 11 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 150650280620625 0 2 3 8 1 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_1 G r1_8) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 7260513510160 1 3 2 4 5 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
                      · exact Or.inr (fast10 9239894041360 1 3 2 6 7 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_1 G b1_4))
                    · exact Or.inr (fast10 8827862397985 0 1 3 2 6 7 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 169906305774625 0 1 3 2 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e28 G with r3_4|b3_4
            · rcases e20 G with r2_4|b2_4
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 167632576991265 0 1 5 4 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 93011815329825 0 1 5 10 11 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e12 G with r1_4|b1_4
                      · rcases e3 G with r0_5|b0_5
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 74320114447905 0 1 10 11 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 654244541985 0 1 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 653996224545 0 1 5 7 6 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 167147246675745 0 1 4 5 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 167495138045985 0 1 5 4 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 19481974305 0 1 5 8 3 2 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_3 G r3_8) (r3_2 G) r2_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 109215019966720 2 3 10 8 9 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6))
                                  · exact Or.inr (fast10 169906026849040 1 3 2 6 7 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                            · exact Or.inr (fast10 11503341675280 1 3 2 6 7 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_1 G b1_10))
                        · exact Or.inr (fast10 10477130232865 0 1 3 2 6 7 8 9 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_0 G b0_5))
                      · exact Or.inr (fast10 9304318550800 1 3 2 6 7 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_1 G b1_4))
                    · exact Or.inr (fast10 8827862397985 0 1 3 2 6 7 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 360936125025 0 2 3 8 9 1 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                · exact Or.inr (fast10 113939196420880 1 3 2 4 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_1 G b1_9))
            · exact Or.inr (fast10 97201992966400 2 3 4 5 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
        · exact Or.inr (fast10 186334555681825 0 1 3 2 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 167844721472545 0 1 3 2 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
  · rcases e27 G with r2_11|b2_11
    · rcases e46 G with r5_10|b5_10
      · rcases e25 G with r2_9|b2_9
        · rcases e26 G with r2_10|b2_10
          · rcases e47 G with r5_11|b5_11
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 70370727397665 0 1 5 11 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 92389045078305 0 1 5 10 11 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e29 G with r3_5|b3_5
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 148434948786465 0 1 7 6 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167559562282785 0 1 5 3 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e28 G with r3_4|b3_4
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 111053228147745 0 1 5 2 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 9019439077665 0 1 9 8 3 4 5 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_0 G r0_2))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 131942556502305 0 1 5 7 6 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                · exact Or.inr (fast10 186059399299105 0 1 9 6 7 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186253521989665 0 1 3 4 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 185849682998305 0 1 3 2 5 4 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e19 G with r1_11|b1_11
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 10264975276065 0 1 5 4 9 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 9241062879265 0 1 3 5 4 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 53075502333985 0 1 11 9 8 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 11504477089825 0 1 3 5 4 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
            · rcases e28 G with r3_4|b3_4
              · rcases e12 G with r1_4|b1_4
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 6150397589025 0 1 4 5 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 111089333536545 0 1 4 5 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 92361245198625 0 1 5 10 11 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                      · exact Or.inr (fast10 151158521869345 0 1 3 2 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                · exact Or.inr (fast10 97201992957985 0 1 4 5 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 106071101550625 0 1 3 4 5 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 111568654185505 0 1 3 2 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 113630238487585 0 1 3 2 9 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
      · rcases e20 G with r2_4|b2_4
        · rcases e39 G with r4_9|b4_9
          · rcases e23 G with r2_7|b2_7
            · rcases e24 G with r2_8|b2_8
              · rcases e29 G with r3_5|b3_5
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 148867864611105 0 1 5 3 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 151066888323105 0 1 5 3 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 73701645449505 0 1 10 11 4 5 3 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_2 G r2_8) (r2_0 G r0_2))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 105555670025505 0 1 5 3 2 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 70811129317665 0 1 5 11 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e21 G with r2_5|b2_5
                              · rcases e12 G with r1_4|b1_4
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 148730422716705 0 1 4 9 8 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 363045718305 0 1 5 8 9 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 92941638971425 0 1 3 10 11 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 111568658563105 0 1 4 5 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 7179730957345 0 1 3 2 5 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 7179731218465 0 1 3 4 5 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 111568658378785 0 1 3 5 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 132377770734625 0 1 3 2 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 158699045025825 0 1 5 4 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_0 G r0_11))
              · exact Or.inr (fast10 186334304023585 0 1 3 2 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e21 G with r2_5|b2_5
            · rcases e34 G with r3_10|b3_10
              · rcases e25 G with r2_9|b2_9
                · rcases e29 G with r3_5|b3_5
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 53356384250145 0 1 11 4 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · exact Or.inr (fast10 57692590047265 0 1 11 10 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 9241062879265 0 1 3 5 4 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 9142281843745 0 1 3 2 9 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 4916031926305 0 1 3 10 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 517985416225 0 1 3 2 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 7733531456545 0 1 3 2 4 5 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 97201988580385 0 1 3 2 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))

theorem b910_7 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (r3_8 : G.red 3 8) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (b7_9 : G.blue 7 9) (_b7_10 : G.blue 7 10) (b4_11 : G.blue 4 11) (r5_8 : G.red 5 8) (r1_3 : G.red 1 3) (b2_7 : G.blue 2 7) (r1_8 : G.red 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · exact Or.inl (fast9 24031736385 0 2 3 1 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
  · rcases e34 G with r3_10|b3_10
    · rcases e55 G with r7_11|b7_11
      · exact Or.inl (fast9 73707385462800 1 3 10 11 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_1 G r1_8))
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 113249784989985 0 1 5 4 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
        · rcases e50 G with r6_10|b6_10
          · exact Or.inl (fast9 7709571516705 0 1 8 5 4 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
          · rcases e45 G with r5_9|b5_9
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 113610478094625 0 1 5 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
              · rcases e12 G with r1_4|b1_4
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 14869170465 0 1 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167147246679585 0 1 4 5 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 92874379114785 0 1 3 10 11 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 442437503265 0 1 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 4913449220385 0 1 3 10 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 515469818145 0 1 3 6 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 31480580385 0 1 4 6 7 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 185819133920545 0 1 6 3 2 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 167128508876065 0 1 6 3 2 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 92938806768225 0 2 3 10 11 1 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 7984349874465 0 1 8 9 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 92804045051905 0 5 4 10 11 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 57619754555425 0 1 11 10 6 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_0 G b0_7))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 113537465747745 0 1 8 9 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 95149216694305 0 1 4 5 11 10 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
            · rcases e30 G with r3_6|b3_6
              · rcases e18 G with r1_10|b1_10
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 113610478094625 0 1 5 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 579894327585 0 1 3 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57213368881185 0 1 11 10 3 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                        · rcases e56 G with r8_10|b8_10
                          · exact Or.inl (fast9 3315837864225 0 1 10 8 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 62017873641505 0 1 11 4 5 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 30943840545 0 1 7 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 111712980631585 0 1 7 6 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 579894327585 0 1 3 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 14869170465 0 1 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 74151006410785 0 1 10 11 4 5 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_0 G b0_7))
                    · exact Or.inr (fast10 74150469544225 0 1 10 11 4 5 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 92950129680640 2 3 6 10 11 4 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7))
    · rcases e45 G with r5_9|b5_9
      · rcases e42 G with r5_6|b5_6
        · rcases e31 G with r3_7|b3_7
          · exact Or.inl (fast9 14869170465 0 1 8 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 442454214945 0 1 4 6 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e7 G with r0_9|b0_9
              · rcases e25 G with r2_9|b2_9
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 30943840545 0 1 7 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 652926661665 0 1 3 2 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 158675543012385 0 1 3 2 9 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 167469488550945 0 1 3 2 9 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) r5_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 167469371569185 0 1 3 2 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e47 G with r5_11|b5_11
                                · rcases e56 G with r8_10|b8_10
                                  · exact Or.inl (fast9 167499435881505 0 1 3 2 9 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 111703516787745 0 1 3 2 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 369526060065 0 1 3 2 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 442452248865 0 1 5 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 6896006432545 0 1 4 9 8 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 591216727585 0 1 4 5 3 2 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                · exact Or.inr (fast10 94560839759905 0 1 4 5 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 5061736617505 0 1 4 10 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 186179148351265 0 1 7 8 9 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 76418893702945 0 1 4 11 10 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 76555795785505 0 1 4 11 10 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 74258498003200 2 3 10 11 4 5 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7))
      · rcases e22 G with r2_6|b2_6
        · rcases e19 G with r1_11|b1_11
          · rcases e6 G with r0_8|b0_8
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 57204676069665 0 1 11 10 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e17 G with r1_9|b1_9
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 223461414945 0 1 9 8 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 30943840545 0 1 7 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 150977569595425 0 1 7 6 9 5 4 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                · exact Or.inr (fast10 113458545002785 0 1 9 5 4 11 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_0 G b0_7))
            · exact Or.inr (fast10 111712645104385 0 7 2 3 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 652926661665 0 1 3 2 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 19198785825 0 1 3 8 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
              · exact Or.inr (fast10 57863688443425 0 1 11 10 3 2 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 74185265455360 2 3 10 11 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))

theorem b910_8 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (r3_8 : G.red 3 8) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (b7_9 : G.blue 7 9) (b7_10 : G.blue 7 10) (b4_11 : G.blue 4 11) (r5_8 : G.red 5 8) (r1_3 : G.red 1 3) (b2_7 : G.blue 2 7) (b1_8 : G.blue 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · rcases e51 G with r6_11|b6_11
    · exact Or.inl (fast9 150650395963425 0 1 3 8 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
    · rcases e34 G with r3_10|b3_10
      · rcases e59 G with r9_11|b9_11
        · exact Or.inl (fast9 113610478094625 0 1 5 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
        · rcases e3 G with r0_5|b0_5
          · rcases e55 G with r7_11|b7_11
            · exact Or.inl (fast9 92360714760225 0 1 3 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e1 G with r0_3|b0_3
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 30943840545 0 1 7 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e25 G with r2_9|b2_9
                  · rcases e2 G with r0_4|b0_4
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57690010179105 0 1 11 10 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 10264979715105 0 1 3 2 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_0 G r0_10))
                        · rcases e29 G with r3_5|b3_5
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 151075477800225 0 1 5 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 369526060065 0 1 3 2 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 298372899585 0 3 2 9 8 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                · exact Or.inr (fast10 130396184707105 0 1 7 5 4 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                          · exact Or.inr (fast10 149096037237520 1 7 2 3 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 132302182037025 0 1 3 8 9 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 579894327585 0 1 3 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                          · exact Or.inr (fast10 158618880735265 0 1 8 9 7 6 3 2 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_0 G b0_4))
                      · exact Or.inr (fast10 132303088648225 0 1 7 8 9 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e30 G with r3_6|b3_6
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 10475498975265 0 1 3 6 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 150663231516705 0 1 3 6 4 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e21 G with r2_5|b2_5
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 225895206945 0 1 9 8 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 436346499105 0 1 3 5 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 150633166747425 0 1 3 6 4 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 92361533632545 0 1 3 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                      · rcases e2 G with r0_4|b0_4
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 57177161551905 0 1 11 10 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                          · rcases e28 G with r3_4|b3_4
                                            · rcases e33 G with r3_9|b3_9
                                              · exact Or.inl (fast9 298909642785 0 1 3 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                              · rcases e9 G with r0_11|b0_11
                                                · exact Or.inl (fast9 167126360158305 0 7 6 4 5 1 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_3 r3_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e26 G with r2_10|b2_10
                                                  · exact Or.inl (fast9 4400603411745 0 1 3 10 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_2 G r2_10) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                                  · exact Or.inr (fast10 186243824515105 0 1 8 7 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 132603363803920 1 7 2 3 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                                        · exact Or.inr (fast10 148860439232545 0 1 8 7 6 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 298909642785 0 1 3 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                · exact Or.inr (fast10 71030762997520 1 7 6 11 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e17 G with r1_9|b1_9
                                · exact Or.inl (fast9 223461411105 0 1 9 8 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 150634258378785 0 1 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e21 G with r2_5|b2_5
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 131941469075745 0 1 3 6 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 113540228749345 0 1 8 9 6 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_0 G b0_7))
                                    · exact Or.inr (fast10 141028093265185 0 1 8 9 2 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e33 G with r3_9|b3_9
                                    · rcases e20 G with r2_4|b2_4
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 150650278524705 0 1 3 8 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 57200382335265 0 1 11 10 3 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                          · rcases e4 G with r0_6|b0_6
                                            · exact Or.inl (fast9 360931944225 0 1 5 8 9 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                                            · rcases e31 G with r3_7|b3_7
                                              · exact Or.inl (fast9 362794278945 0 1 5 8 9 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                              · exact Or.inr (fast10 167415577077025 0 1 8 9 2 3 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 141028094248225 0 1 8 9 2 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                    · rcases e20 G with r2_4|b2_4
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e17 G with r1_9|b1_9
                                          · exact Or.inl (fast9 223465723425 0 1 9 8 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e21 G with r2_5|b2_5
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 150633198204705 0 1 3 5 4 6 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_11 (r11_10 G) (r10_0 G r0_10))
                                              · rcases e19 G with r1_11|b1_11
                                                · exact Or.inl (fast9 57174732068385 0 1 11 10 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                                · rcases e37 G with r4_7|b4_7
                                                  · exact Or.inl (fast9 19198785825 0 1 3 8 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                                  · exact Or.inr (fast10 123435758474785 0 1 8 9 3 2 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_0 G b0_7))
                                            · exact Or.inr (fast10 141028093265185 0 1 8 9 2 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 150923657631265 0 1 8 9 3 2 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 141028094248225 0 1 8 9 2 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 148860439232545 0 1 8 7 6 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 158620130436385 0 1 8 9 2 3 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_0 G b0_7))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167126360158305 0 7 6 4 5 1 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_3 r3_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 186107492853025 0 1 8 9 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 150923657635105 0 1 8 9 2 3 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                    · exact Or.inr (fast10 71030762993680 1 7 6 11 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
              · exact Or.inr (fast10 113539691882785 0 1 8 9 6 11 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 148723538133025 0 1 8 9 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
      · rcases e3 G with r0_5|b0_5
        · rcases e9 G with r0_11|b0_11
          · rcases e12 G with r1_4|b1_4
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 10475431866945 0 2 3 1 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 158909501616705 0 2 3 1 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                · rcases e5 G with r0_7|b0_7
                  · rcases e42 G with r5_6|b5_6
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 158349124841505 0 1 3 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 150654572259105 0 1 4 5 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 167125890511905 0 1 3 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 363334152225 0 1 3 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 179728619741440 2 3 10 6 7 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_2 G b2_11))
                        · exact Or.inr (fast10 144334115119360 2 3 10 9 8 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
                    · exact Or.inr (fast10 74258498003200 2 3 10 11 4 5 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7))
                  · exact Or.inr (fast10 113540228745505 0 1 8 9 6 11 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_0 G b0_7))
            · exact Or.inr (fast10 57838043026960 1 4 11 10 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
          · exact Or.inr (fast10 186106922436385 0 1 8 9 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 148448039494945 0 1 8 7 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
  · rcases e45 G with r5_9|b5_9
    · rcases e35 G with r3_11|b3_11
      · rcases e20 G with r2_4|b2_4
        · rcases e42 G with r5_6|b5_6
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 363334152225 0 1 3 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (fast9 70370194897185 0 1 3 11 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 75866410858785 0 1 3 11 10 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e43 G with r5_7|b5_7
                  · rcases e30 G with r3_6|b3_6
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 223446849825 0 1 9 8 3 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 76278627055905 0 1 3 11 10 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 362797412385 0 1 3 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 515469818145 0 1 3 6 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                            · exact Or.inr (fast10 167350834431265 0 1 9 8 2 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                    · exact Or.inr (fast10 169614784882465 0 1 8 9 6 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169614255849505 0 1 8 9 6 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169614004191265 0 1 8 9 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 169614248511265 0 1 8 9 6 7 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_4 b4_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 169614248019745 0 1 8 9 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 169751157932065 0 1 8 7 6 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_9 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (r3_8 : G.red 3 8) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (b7_9 : G.blue 7 9) (b7_10 : G.blue 7 10) (b4_11 : G.blue 4 11) (r5_8 : G.red 5 8) (b1_3 : G.blue 1 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · rcases e21 G with r2_5|b2_5
    · rcases e31 G with r3_7|b3_7
      · exact Or.inl (fast9 654532964385 0 1 5 4 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e22 G with r2_6|b2_6
        · exact Or.inl (fast9 652922353185 0 1 5 4 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e9 G with r0_11|b0_11
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 167632576730145 0 1 5 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e3 G with r0_5|b0_5
              · rcases e12 G with r1_4|b1_4
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 35778688545 0 1 4 6 7 2 3 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_0 G r0_5))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 652907607585 0 1 4 6 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 130104132378880 2 3 7 8 9 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_2 G b2_6))
                · exact Or.inr (fast10 167633983513360 1 3 2 6 7 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_1 G b1_4))
              · exact Or.inr (fast10 148435775337505 0 1 3 2 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 186262078108705 0 1 3 2 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e30 G with r3_6|b3_6
      · rcases e17 G with r1_9|b1_9
        · exact Or.inl (fast9 223461411105 0 1 9 8 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
        · exact Or.inr (fast10 113939195437840 1 3 2 5 4 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_1 G b1_9))
      · exact Or.inr (fast10 148732094521600 2 3 6 9 8 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
  · rcases e20 G with r2_4|b2_4
    · rcases e26 G with r2_10|b2_10
      · rcases e29 G with r3_5|b3_5
        · rcases e55 G with r7_11|b7_11
          · exact Or.inl (fast9 131943093242145 0 1 5 4 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
          · rcases e21 G with r2_5|b2_5
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 132375190194465 0 1 5 3 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 19733632545 0 1 5 8 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e45 G with r5_9|b5_9
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 150920978899200 2 3 8 9 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_2 G r2_10))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 30943840545 0 1 7 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167147245692705 0 1 5 4 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e56 G with r8_10|b8_10
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 57196087372065 0 1 11 10 8 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 6627221866785 0 1 5 4 6 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 298621208865 0 1 5 9 8 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 186325747643425 0 1 3 2 7 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 167836165092385 0 1 3 2 8 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 298621208865 0 1 5 9 8 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                              · exact Or.inr (fast10 186334304023585 0 1 3 2 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 10338579022080 2 7 6 4 5 9 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_2 G r2_10))
                          · exact Or.inr (fast10 92941633073185 0 1 3 10 11 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 123872595162145 0 1 3 2 7 6 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_4 G b4_11) b4_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e34 G with r3_10|b3_10
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 167152129962240 2 7 6 4 5 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_2 G r2_11))
                        · exact Or.inr (fast10 88513529132065 0 1 3 2 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 92911575642145 0 1 3 10 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 130430918997025 0 1 3 2 7 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 123834801206305 0 1 3 2 5 4 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 113939195441185 0 1 3 5 4 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
      · rcases e51 G with r6_11|b6_11
        · rcases e43 G with r5_7|b5_7
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 105583268366625 0 1 5 4 6 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 111770232435745 0 1 3 2 10 11 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 111740293952545 0 1 3 2 10 11 4 5 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 b7_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 111778788815905 0 1 3 2 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 113939191247905 0 1 3 2 4 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))

theorem b910_10 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (r3_8 : G.red 3 8) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (b7_9 : G.blue 7 9) (b7_10 : G.blue 7 10) (b4_11 : G.blue 4 11) (b5_8 : G.blue 5 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · rcases e30 G with r3_6|b3_6
    · rcases e9 G with r0_11|b0_11
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 167495138045985 0 1 5 4 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 167125854746145 0 1 5 4 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 167125841162865 0 2 3 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e7 G with r0_9|b0_9
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 654532964385 0 1 5 4 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                · exact Or.inr (fast10 93012792582400 2 3 7 10 11 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
              · exact Or.inr (fast10 74386843697185 0 1 10 11 4 5 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_0 G b0_9))
      · rcases e18 G with r1_10|b1_10
        · rcases e22 G with r2_6|b2_6
          · rcases e12 G with r1_4|b1_4
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 74036780497185 0 1 10 11 9 8 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 113251107178785 0 1 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 369505827105 0 1 4 5 9 8 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 94558138628385 0 1 4 5 11 10 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 111052939544865 0 1 4 3 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 225603639585 0 1 9 8 3 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 9897302591265 0 1 5 4 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 169558136061985 0 1 9 6 7 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 148434157070625 0 1 5 4 6 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · exact Or.inr (fast10 186253526114560 2 3 4 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e11 G with r1_3|b1_3
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 150633184637985 0 1 3 2 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e17 G with r1_9|b1_9
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 150663225107745 0 1 4 6 2 3 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 113249784989985 0 1 5 4 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 10119060936225 0 1 9 8 3 2 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) r4_10 (r10_0 G r0_10))
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 223479290145 0 1 9 8 3 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 111641890136320 2 3 5 4 10 11 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e40 G with r4_10|b4_10
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 9897307026465 0 1 3 2 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 129742510831905 0 1 3 5 4 10 11 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_0 G r0_2))
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 5500111709985 0 1 5 4 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e35 G with r3_11|b3_11
                                          · exact Or.inl (fast9 150633180329505 0 1 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                          · exact Or.inr (fast10 123371330636065 0 1 9 8 5 4 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_0 G b0_7))
                                    · exact Or.inr (fast10 176129437169185 0 1 9 6 7 2 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 186050810478625 0 1 9 6 7 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186025775556385 0 1 9 5 4 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 176404348613665 0 1 3 2 7 6 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e17 G with r1_9|b1_9
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 223479290145 0 1 9 8 3 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                            · rcases e10 G with r1_2|b1_2
                              · rcases e2 G with r0_4|b0_4
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 362791121505 0 2 3 8 9 1 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 169905422881825 0 1 7 2 3 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169876277839105 0 4 5 3 2 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 11504477815585 0 1 2 3 5 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 169558136061985 0 1 9 6 7 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 176404348613665 0 1 3 2 7 6 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 186253526106145 0 1 4 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e17 G with r1_9|b1_9
            · rcases e29 G with r3_5|b3_5
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 113249784989985 0 1 5 4 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 3300805462305 0 1 10 3 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e55 G with r7_11|b7_11
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 73668722395425 0 1 10 11 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 151069690896640 2 3 4 5 8 9 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 225895206945 0 1 9 8 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 76072468515105 0 1 9 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 9019438094625 0 1 9 8 3 5 4 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_10 (r10_2 G r2_10) (r2_0 G r0_2))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e31 G with r3_7|b3_7
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 111080742619425 0 1 5 4 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 225076334625 0 1 9 8 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e38 G with r4_8|b4_8
                                          · exact Or.inl (fast9 225318373665 0 1 9 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 186180224354305 0 5 4 8 9 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 186180225337345 0 4 5 8 9 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 169695038152960 2 3 7 6 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
                                · exact Or.inr (fast10 176575290430465 0 7 6 2 3 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 654532964385 0 1 5 4 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 223447832865 0 1 9 8 3 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                              · exact Or.inr (fast10 185968954443265 0 9 8 7 6 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 167423100002560 2 3 7 9 8 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6))
                    · exact Or.inr (fast10 175953628705825 0 1 3 2 6 7 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 95212885254400 2 3 5 4 11 10 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
            · rcases e21 G with r2_5|b2_5
              · rcases e40 G with r4_10|b4_10
                · rcases e8 G with r0_10|b0_10
                  · rcases e11 G with r1_3|b1_3
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 150635075884065 0 1 5 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 9897336394785 0 1 5 2 3 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 93012792582400 2 3 7 10 11 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6))
                    · exact Or.inr (fast10 175953628705825 0 1 3 2 6 7 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 169558136061985 0 1 9 6 7 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 186050810478625 0 1 9 6 7 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186043073562145 0 1 9 8 5 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 179663943565345 0 1 10 7 6 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
    · rcases e23 G with r2_7|b2_7
      · rcases e8 G with r0_10|b0_10
        · exact Or.inl (fast9 9897302591265 0 1 5 4 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_0 G r0_10))
        · rcases e17 G with r1_9|b1_9
          · exact Or.inl (fast9 654246639120 1 5 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
          · exact Or.inr (fast10 169558136061985 0 1 9 6 7 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 150932187193600 2 3 6 9 8 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7))
  · rcases e23 G with r2_7|b2_7
    · rcases e17 G with r1_9|b1_9
      · exact Or.inl (fast9 654246639120 1 5 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
      · rcases e6 G with r0_8|b0_8
        · exact Or.inl (fast9 40352646945 0 1 5 4 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_0 G r0_8))
        · exact Or.inr (fast10 129992899428385 0 1 9 6 7 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_0 G b0_8))
    · exact Or.inr (fast10 74249941623040 2 3 10 11 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))

theorem b910_11 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (r7_10 : G.red 7 10) (b2_11 : G.blue 2 11) (b3_10 : G.blue 3 10) (b3_11 : G.blue 3 11) (r0_9 : G.red 0 9) (b8_10 : G.blue 8 10) (b9_11 : G.blue 9 11) (r5_7 : G.red 5 7) (_b8_11 : G.blue 8 11) (r3_6 : G.red 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e24 G with r2_8|b2_8
  · exact Or.inl (fast9 652922349345 0 1 5 4 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
  · rcases e16 G with r1_8|b1_8
    · exact Or.inl (fast9 652908769905 0 2 3 6 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_0 G r0_9))
    · rcases e37 G with r4_7|b4_7
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 57176064690465 0 1 11 10 7 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
        · rcases e39 G with r4_9|b4_9
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 345328879905 0 1 5 4 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 619636614945 0 1 5 7 6 3 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 r4_9 (r9_0 G r0_9))
              · rcases e42 G with r5_6|b5_6
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 7216962220545 0 2 3 6 7 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 111051868768545 0 1 5 7 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 132230611083520 2 3 8 9 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                · exact Or.inr (fast10 176137773226000 1 8 9 7 6 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_1 G b1_11))
          · rcases e3 G with r0_5|b0_5
            · rcases e23 G with r2_7|b2_7
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 9897839453985 0 1 5 4 6 3 2 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_10 (r10_0 G r0_10))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 75868033550625 0 1 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 134428188055585 0 1 8 9 4 5 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
              · rcases e42 G with r5_6|b5_6
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 75868033550625 0 1 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 6598532827425 0 1 5 4 7 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 132232000119040 2 3 8 9 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7))
                    · exact Or.inr (fast10 74185516130560 2 3 10 11 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
                · exact Or.inr (fast10 176138594064400 1 8 9 4 5 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_1 G b1_11))
            · exact Or.inr (fast10 130305023890465 0 1 8 2 3 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
      · rcases e47 G with r5_11|b5_11
        · exact Or.inl (fast9 75868033550625 0 1 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
        · rcases e4 G with r0_6|b0_6
          · rcases e49 G with r6_9|b6_9
            · rcases e17 G with r1_9|b1_9
              · rcases e2 G with r0_4|b0_4
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57794563080225 0 1 11 10 7 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_0 G r0_9))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 433867797105 0 2 3 6 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e1 G with r0_3|b0_3
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 654817907745 0 1 5 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 9416551191585 0 1 5 2 3 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_0 G r0_9))
                            · exact Or.inr (fast10 179518737752320 2 3 10 9 8 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_2 G b2_11))
                        · exact Or.inr (fast10 140751790319905 0 1 8 6 7 4 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 185827185755920 1 8 6 7 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                · rcases e23 G with r2_7|b2_7
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 654029382945 0 1 5 7 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 619958449185 0 1 3 2 7 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 88405862659105 0 1 3 2 11 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                  · exact Or.inr (fast10 94848179402785 0 1 8 9 11 10 3 2 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_4 G b4_7) (b4_0 G b0_4))
              · rcases e5 G with r0_7|b0_7
                · rcases e14 G with r1_6|b1_6
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 433912580385 0 1 5 4 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 111051868768545 0 1 5 7 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                      · rcases e3 G with r0_5|b0_5
                        · rcases e10 G with r1_2|b1_2
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 9897843770145 0 1 2 3 6 4 5 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 134363763546145 0 1 9 8 4 5 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 93086806454800 1 2 3 10 11 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) (b9_1 G b1_9))
                        · exact Or.inr (fast10 105568277189665 0 1 8 2 3 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 106279810139920 1 6 7 4 5 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
                · exact Or.inr (fast10 129757950333985 0 1 8 2 3 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_0 G b0_7))
            · exact Or.inr (fast10 179583162261760 2 3 10 8 9 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_2 G b2_11))
          · exact Or.inr (fast10 105568592745505 0 1 8 2 3 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_12 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (r7_10 : G.red 7 10) (b2_11 : G.blue 2 11) (b3_10 : G.blue 3 10) (b3_11 : G.blue 3 11) (r0_9 : G.red 0 9) (b8_10 : G.blue 8 10) (b9_11 : G.blue 9 11) (r5_7 : G.red 5 7) (b8_11 : G.blue 8 11) (b3_6 : G.blue 3 6) (r7_9 : G.red 7 9) (r1_4 : G.red 1 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e24 G with r2_8|b2_8
  · exact Or.inl (fast9 517093984545 0 1 5 4 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
  · rcases e33 G with r3_9|b3_9
    · exact Or.inl (fast9 482734278945 0 1 5 4 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
    · rcases e18 G with r1_10|b1_10
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 113870407729185 0 1 5 4 6 11 10 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_0 G r0_9))
        · rcases e45 G with r5_9|b5_9
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 276324387105 0 1 5 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
            · rcases e46 G with r5_10|b5_10
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 6152125612065 0 1 4 5 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167539501105185 0 1 4 6 7 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 7251321618465 0 1 4 6 7 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e23 G with r2_7|b2_7
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 92361245198625 0 1 5 10 11 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 619926991905 0 1 3 2 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 3953354145825 0 1 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 3918994409505 0 1 10 5 4 6 7 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_0 G r0_9))
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 3575683352865 0 1 10 9 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 151343495061760 2 3 4 5 8 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9))
                                    · exact Or.inr (fast10 140760702333985 0 1 3 2 8 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 140761805304865 0 1 3 2 8 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 620745863745 0 2 3 1 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 3850274933025 0 1 10 5 4 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                            · exact Or.inr (fast10 186334270469665 0 1 3 6 7 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 176575575642145 0 1 7 6 3 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
              · rcases e23 G with r2_7|b2_7
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 290033371425 0 1 8 9 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 371636504865 0 1 4 5 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167126646456945 0 2 7 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e52 G with r7_8|b7_8
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 298084469025 0 1 5 9 8 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                              · exact Or.inr (fast10 185830425974305 0 1 8 6 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 185831516495905 0 1 8 7 6 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185832053358625 0 1 8 3 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 131954391012385 0 1 8 2 3 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 146744692384000 2 3 4 5 10 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
          · rcases e37 G with r4_7|b4_7
            · rcases e2 G with r0_4|b0_4
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 3952566730785 0 1 10 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e28 G with r3_4|b3_4
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 75867916568865 0 1 5 11 10 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 654453326625 0 1 2 3 4 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_7 (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167127653106465 0 1 2 3 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 620745732705 0 2 3 4 5 1 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 113870320780065 0 1 2 3 4 11 10 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 176428725912865 0 1 6 3 2 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 111051751786785 0 1 5 7 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e6 G with r0_8|b0_8
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167341596147825 0 8 9 7 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 176428759466785 0 1 2 3 6 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 106214633980705 0 1 2 3 6 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 141244389475105 0 1 2 3 6 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 141174122758945 0 1 2 3 8 9 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167126646456945 0 2 7 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 653714063985 0 2 7 6 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e5 G with r0_7|b0_7
                            · rcases e55 G with r7_11|b7_11
                              · rcases e8 G with r0_10|b0_10
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 151068768141345 0 1 4 5 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 150634976466465 0 1 4 5 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e31 G with r3_7|b3_7
                                      · exact Or.inl (fast9 9896770024065 0 2 3 7 6 4 5 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 176211927396385 0 1 8 9 5 4 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 169887439148065 0 1 8 2 3 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 176212179054625 0 1 8 9 5 4 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 141028092178465 0 1 8 9 5 4 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 176511151132705 0 1 7 6 3 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 148806276686080 2 3 4 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
              · rcases e15 G with r1_7|b1_7
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 620745863745 0 2 3 1 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 130313612833825 0 1 3 2 8 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 580703114785 0 1 7 6 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 186333991870720 2 3 6 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
      · rcases e5 G with r0_7|b0_7
        · rcases e44 G with r5_8|b5_8
          · rcases e4 G with r0_6|b0_6
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 76520755494945 0 1 4 11 10 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 443799505185 0 1 4 6 7 9 8 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_0 G r0_2))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167561442557985 0 1 4 5 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 179581181585185 0 1 10 8 9 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_0 G b0_11))
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 435675171105 0 1 4 5 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 109215012128545 0 1 10 8 9 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
          · rcases e2 G with r0_4|b0_4
            · rcases e41 G with r4_11|b4_11
              · rcases e4 G with r0_6|b0_6
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 130031628582945 0 1 8 9 7 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_0 G r0_6))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 113251996480545 0 1 3 2 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 75867920501025 0 1 4 11 10 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 76520865595425 0 1 4 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e37 G with r4_7|b4_7
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 129743785036065 0 1 5 6 7 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 111704586780705 0 1 5 7 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 94559882479905 0 1 5 4 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 169905489322000 1 3 7 6 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                            · exact Or.inr (fast10 169906057519120 1 3 5 4 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e14 G with r1_6|b1_6
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 95041338212385 0 1 5 4 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 7698279340065 0 1 5 4 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 167561505472545 0 1 4 6 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 94559882483745 0 1 5 4 11 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 130105987989760 2 4 5 8 9 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_2 G b2_7))
                                · exact Or.inr (fast10 186380110362145 0 1 8 5 4 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 74320121865505 0 1 10 11 2 4 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                        · exact Or.inr (fast10 169904651449360 1 6 3 2 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 130030145984545 0 1 8 9 3 10 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) (b5_0 G b0_5))
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 94559882479905 0 1 5 4 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 109215012128545 0 1 10 8 9 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e3 G with r0_5|b0_5
                · rcases e6 G with r0_8|b0_8
                  · rcases e23 G with r2_7|b2_7
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 590296199745 0 2 3 1 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 57794563080225 0 1 11 10 7 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_0 G r0_9))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 620492969505 0 1 4 5 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 414283241505 0 1 5 4 6 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 590142965025 0 1 4 5 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 109212437293345 0 1 10 8 9 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 590394761985 0 3 2 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e37 G with r4_7|b4_7
                              · rcases e31 G with r3_7|b3_7
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 653915402865 0 2 3 7 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 169539614037520 1 8 9 6 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                                · exact Or.inr (fast10 169695038152720 1 3 7 6 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                              · exact Or.inr (fast10 11585259381520 1 3 2 5 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_1 G b1_10))
                          · exact Or.inr (fast10 74247257301025 0 1 10 11 4 5 8 9 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_0 G b0_3))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e49 G with r6_9|b6_9
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 57794563080225 0 1 11 10 7 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_0 G r0_9))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 95178492936225 0 1 4 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                            · rcases e20 G with r2_4|b2_4
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 590394622545 0 2 4 5 1 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 169351407227920 1 6 7 2 3 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                              · exact Or.inr (fast10 113613313573120 2 4 5 8 9 11 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_2 G b2_7))
                        · exact Or.inr (fast10 74249941623040 2 3 10 11 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
                      · exact Or.inr (fast10 109215012124705 0 1 10 8 9 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e45 G with r5_9|b5_9
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 620714406945 0 1 3 2 6 4 5 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_9 (r9_0 G r0_9))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 620463605025 0 1 4 3 2 6 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
                          · rcases e25 G with r2_9|b2_9
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 551174760225 0 1 4 6 7 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 6117765875745 0 1 4 5 10 7 6 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 144697452750625 0 1 10 5 4 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 74053836109345 0 1 10 11 9 2 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 109513084978465 0 1 10 3 2 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e15 G with r1_7|b1_7
                        · rcases e31 G with r3_7|b3_7
                          · rcases e45 G with r5_9|b5_9
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 414251780385 0 1 6 4 5 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 129785382065185 0 1 6 2 3 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 109513084978465 0 1 10 3 2 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 74330683770145 0 1 10 11 2 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 151157951456545 0 1 7 6 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                      · exact Or.inr (fast10 3343474246945 0 1 10 3 2 6 7 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 144542840472865 0 1 10 3 2 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 109367057335585 0 1 10 3 2 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 109215263786785 0 1 10 8 9 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_13 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (r7_10 : G.red 7 10) (b2_11 : G.blue 2 11) (b3_10 : G.blue 3 10) (b3_11 : G.blue 3 11) (r0_9 : G.red 0 9) (b8_10 : G.blue 8 10) (b9_11 : G.blue 9 11) (_r5_7 : G.red 5 7) (b8_11 : G.blue 8 11) (b3_6 : G.blue 3 6) (r7_9 : G.red 7 9) (b1_4 : G.blue 1 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e44 G with r5_8|b5_8
  · rcases e4 G with r0_6|b0_6
    · rcases e28 G with r3_4|b3_4
      · exact Or.inl (fast9 509110137345 0 2 3 4 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
      · rcases e8 G with r0_10|b0_10
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 150930291359745 0 6 7 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 150930290901105 0 6 7 9 8 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 10121213510145 0 2 9 8 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
              · rcases e5 G with r0_7|b0_7
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 10404614111265 0 1 6 4 5 8 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_0 G r0_10))
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 654000402945 0 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 57610980198160 1 4 11 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6))
                · exact Or.inr (fast10 70805371455265 0 1 4 11 8 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e23 G with r2_7|b2_7
          · rcases e29 G with r3_5|b3_5
            · rcases e15 G with r1_7|b1_7
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 654566245665 0 1 5 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 207391057185 0 1 9 7 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 111051638572065 0 1 7 2 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 654819275265 0 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 169906305974305 0 1 4 3 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169548221734945 0 1 9 8 6 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 134729701545505 0 1 7 6 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 134728833521185 0 1 4 5 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
          · rcases e29 G with r3_5|b3_5
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 370498636065 0 1 6 7 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 169905735361825 0 1 6 7 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 134728833521185 0 1 4 5 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
    · rcases e31 G with r3_7|b3_7
      · exact Or.inl (fast9 654000402945 0 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e45 G with r5_9|b5_9
        · rcases e38 G with r4_8|b4_8
          · rcases e47 G with r5_11|b5_11
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 3952535273505 0 1 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 109215012128545 0 1 10 8 9 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 88405899968545 0 1 4 5 11 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 105916477441825 0 1 4 8 9 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 8068536696865 0 1 4 5 9 8 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
  · rcases e5 G with r0_7|b0_7
    · rcases e4 G with r0_6|b0_6
      · rcases e15 G with r1_7|b1_7
        · rcases e8 G with r0_10|b0_10
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 517093984545 0 1 5 4 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
            · rcases e9 G with r0_11|b0_11
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 167561441574945 0 1 5 4 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e14 G with r1_6|b1_6
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 620745732705 0 2 3 4 5 1 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 10404645568545 0 1 5 4 6 8 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_0 G r0_10))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 167127751524945 0 2 4 5 1 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 94559882483745 0 1 5 4 11 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 167126646456945 0 2 7 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 414251784225 0 1 6 4 5 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 169621247391760 1 4 5 9 8 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                            · exact Or.inr (fast10 113613313573120 2 4 5 8 9 11 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_2 G b2_7))
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 167540019167265 0 1 6 4 5 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 151002464626465 0 1 4 5 9 8 2 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                  · rcases e31 G with r3_7|b3_7
                    · rcases e45 G with r5_9|b5_9
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 9897302587425 0 1 5 4 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 113610646001680 1 4 5 8 9 11 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_1 G b1_6))
                      · exact Or.inr (fast10 130038895908880 1 4 5 9 8 10 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_1 G b1_6))
                    · exact Or.inr (fast10 105916480522000 1 4 5 8 9 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6))
              · rcases e52 G with r7_8|b7_8
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 10340221059105 0 1 5 4 6 9 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_0 G r0_10))
                  · exact Or.inr (fast10 176355774007585 0 1 4 5 8 9 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 175945067759905 0 1 4 5 8 7 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 134574214715425 0 1 4 5 8 9 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 105916732180240 1 4 5 8 9 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7))
      · exact Or.inr (fast10 123579266209825 0 1 4 5 8 9 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_0 G b0_6))
    · exact Or.inr (fast10 123581933781025 0 1 4 5 8 9 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_14 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (_b3_8 : G.blue 3 8) (r7_10 : G.red 7 10) (b2_11 : G.blue 2 11) (b3_10 : G.blue 3 10) (b3_11 : G.blue 3 11) (r0_9 : G.red 0 9) (b8_10 : G.blue 8 10) (b9_11 : G.blue 9 11) (r5_7 : G.red 5 7) (_b8_11 : G.blue 8 11) (b3_6 : G.blue 3 6) (b7_9 : G.blue 7 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · rcases e14 G with r1_6|b1_6
    · rcases e9 G with r0_11|b0_11
      · exact Or.inl (fast9 167127751524945 0 2 4 5 1 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e18 G with r1_10|b1_10
        · rcases e38 G with r4_8|b4_8
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 654251065905 0 2 1 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 186334555685665 0 1 2 3 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e46 G with r5_10|b5_10
            · rcases e21 G with r2_5|b2_5
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 619636492065 0 1 5 7 6 4 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_0 G r0_9))
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 653996197665 0 1 5 7 6 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 75868034042145 0 1 5 11 10 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e11 G with r1_3|b1_3
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 6599088878625 0 1 3 2 5 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 654282261105 0 2 4 5 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 141026704125985 0 1 8 9 7 6 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 175952807613985 0 1 7 6 3 2 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 176365661335585 0 1 3 6 7 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 113628789940480 2 3 6 7 9 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
            · exact Or.inr (fast10 186187965210880 2 3 6 7 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
        · exact Or.inr (fast10 179582900668705 0 1 10 8 9 7 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_0 G b0_11))
    · rcases e9 G with r0_11|b0_11
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 167127750607905 0 1 5 2 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e38 G with r4_8|b4_8
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 111704586780705 0 1 5 7 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 148804572094720 2 3 6 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
          · exact Or.inr (fast10 113628789940480 2 3 6 7 9 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
      · exact Or.inr (fast10 183988933134625 0 1 6 7 9 8 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_0 G b0_11))
  · rcases e44 G with r5_8|b5_8
    · rcases e18 G with r1_10|b1_10
      · exact Or.inl (fast9 3952535273505 0 1 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e9 G with r0_11|b0_11
        · exact Or.inl (fast9 167278075510785 0 9 8 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
        · exact Or.inr (fast10 179582900668705 0 1 10 8 9 7 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_0 G b0_11))
    · exact Or.inr (fast10 113628788957440 2 3 6 7 9 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4))

theorem b910_15 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (r7_10 : G.red 7 10) (b2_11 : G.blue 2 11) (b3_10 : G.blue 3 10) (b3_11 : G.blue 3 11) (r0_9 : G.red 0 9) (b8_10 : G.blue 8 10) (b9_11 : G.blue 9 11) (b5_7 : G.blue 5 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · rcases e22 G with r2_6|b2_6
    · rcases e57 G with r8_11|b8_11
      · exact Or.inl (fast9 130396616589825 0 2 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
      · rcases e39 G with r4_9|b4_9
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 75868034042145 0 1 5 11 10 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
          · rcases e49 G with r6_9|b6_9
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57794523301665 0 1 11 10 7 6 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_4 r4_9 (r9_0 G r0_9))
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167127750542625 0 1 5 4 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e30 G with r3_6|b3_6
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 654818149665 0 1 5 4 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 3918168356385 0 1 10 7 6 2 3 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 r4_9 (r9_0 G r0_9))
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 620743648545 0 1 5 4 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 5499289635105 0 1 5 4 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 652955903265 0 1 5 4 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 179874963914785 0 1 10 4 5 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 109434055443745 0 1 10 3 2 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 73699501434145 0 1 10 11 2 3 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 652955903265 0 1 5 4 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 652908769905 0 2 3 6 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 175936161417505 0 1 8 6 7 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_0 G b0_11))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 6886846171425 0 1 8 9 4 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · exact Or.inr (fast10 184272406585600 2 3 6 7 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e38 G with r4_8|b4_8
                        · rcases e40 G with r4_10|b4_10
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 6117764892705 0 1 5 4 10 7 6 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 176211897640225 0 1 8 9 2 3 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 185832052375585 0 1 8 3 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 175936478939425 0 1 8 4 5 7 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 88250968072225 0 1 8 9 11 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_3 G b3_11) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
            · rcases e11 G with r1_3|b1_3
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 8316751721505 0 1 3 2 6 7 10 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_4 G r4_10) r4_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 186106930274560 2 3 8 9 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 94560016664865 0 1 5 4 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                · exact Or.inr (fast10 179583161278720 2 3 10 8 9 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_2 G b2_11))
        · rcases e11 G with r1_3|b1_3
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167127747474465 0 1 3 2 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e30 G with r3_6|b3_6
              · rcases e15 G with r1_7|b1_7
                · rcases e4 G with r0_6|b0_6
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 75868033550625 0 1 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 113251996480545 0 1 3 2 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 652955903265 0 1 5 4 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 9416548365345 0 1 3 2 4 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_0 G r0_9))
                            · exact Or.inr (fast10 186381521854720 2 3 8 6 7 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_2 G b2_11))
                          · exact Or.inr (fast10 74395148427520 2 3 10 11 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
                  · exact Or.inr (fast10 176365085493505 0 6 7 5 4 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 176365051939105 0 1 7 5 4 9 8 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 186333990887680 2 3 6 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
          · rcases e4 G with r0_6|b0_6
            · rcases e48 G with r6_8|b6_8
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 654567473745 0 2 4 5 1 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                · exact Or.inr (fast10 76375802782480 1 3 2 11 10 8 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_1 G b1_7))
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167127750542625 0 1 5 4 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 9416551433505 0 1 5 4 2 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_0 G r0_9))
                  · exact Or.inr (fast10 186381521854720 2 3 8 6 7 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_2 G b2_11))
            · exact Or.inr (fast10 88375839634465 0 1 3 2 11 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
    · rcases e41 G with r4_11|b4_11
      · rcases e39 G with r4_9|b4_9
        · rcases e17 G with r1_9|b1_9
          · rcases e31 G with r3_7|b3_7
            · exact Or.inl (fast9 94559882479905 0 1 5 4 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e38 G with r4_8|b4_8
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 130362257191425 0 2 3 6 7 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_0 G r0_9))
                · rcases e16 G with r1_8|b1_8
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 9085835872545 0 1 8 9 4 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_10 (r10_2 G r2_10) (r2_0 G r0_2))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167415510269985 0 1 8 9 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 111704633966625 0 1 6 7 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 184272400963105 0 1 6 7 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 184272149308705 0 1 7 6 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e3 G with r0_5|b0_5
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 113475334766625 0 1 9 8 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 5052327985185 0 1 5 10 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 113265174660385 0 1 8 3 2 11 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 88251253683745 0 1 8 9 11 2 3 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                    · exact Or.inr (fast10 88250850637345 0 1 8 9 11 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 74039238795520 2 3 10 11 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6))
          · rcases e5 G with r0_7|b0_7
            · rcases e4 G with r0_6|b0_6
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 132313181847585 0 1 5 4 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 113539759276065 0 1 8 9 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e3 G with r0_5|b0_5
                      · rcases e12 G with r1_4|b1_4
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 132304592044065 0 1 5 8 9 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 167127747351585 0 1 4 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 167127747474465 0 1 3 2 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 167424100073505 0 1 4 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 167497017065505 0 1 5 4 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 7698885387105 0 3 2 4 5 1 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 150857874188065 0 1 9 8 7 6 2 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 169906026849040 1 3 2 6 7 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                            · exact Or.inr (fast10 185831797065505 0 1 8 5 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 9523103430160 1 4 5 7 6 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 88251253679905 0 1 8 9 11 3 2 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                    · exact Or.inr (fast10 88250968049185 0 1 8 9 11 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_2 G b2_11) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 75868034042145 0 1 5 11 10 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
                · exact Or.inr (fast10 123371232712225 0 1 9 8 3 2 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_5 G b5_11) b5_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 129968545749025 0 1 9 8 3 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 92786771042560 2 3 8 10 11 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6))
      · exact Or.inr (fast10 109215020949760 2 3 10 8 9 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6))
  · rcases e49 G with r6_9|b6_9
    · rcases e16 G with r1_8|b1_8
      · rcases e51 G with r6_11|b6_11
        · rcases e48 G with r6_8|b6_8
          · rcases e17 G with r1_9|b1_9
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 94572831082785 0 1 8 6 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 10048199065665 0 9 8 1 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                · rcases e15 G with r1_7|b1_7
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 287854463265 0 1 8 9 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 132240266952720 1 5 4 9 8 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e5 G with r0_7|b0_7
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 92359883196705 0 1 7 10 11 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 76520868544545 0 1 5 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 652958118465 0 2 3 1 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 134728835740705 0 1 3 2 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 169905151567105 0 7 5 4 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 11584651351585 0 1 6 7 3 2 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e45 G with r5_9|b5_9
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167149225377825 0 1 5 4 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 176575505331745 0 1 7 5 4 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 11584339854625 0 1 7 3 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 169905416979745 0 1 7 3 2 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e5 G with r0_7|b0_7
              · rcases e3 G with r0_5|b0_5
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 95178491953185 0 1 5 4 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 6152124629025 0 1 5 4 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 652908769905 0 2 3 6 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 184272406585600 2 3 6 7 5 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11))
                · exact Or.inr (fast10 129965721475105 0 1 9 8 3 10 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 5723590780705 0 1 9 8 10 3 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_0 G b0_7))
          · exact Or.inr (fast10 74038921273600 2 3 10 11 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
        · exact Or.inr (fast10 109214703427840 2 3 10 8 9 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
      · rcases e4 G with r0_6|b0_6
        · rcases e9 G with r0_11|b0_11
          · rcases e30 G with r3_6|b3_6
            · rcases e50 G with r6_10|b6_10
              · rcases e15 G with r1_7|b1_7
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 130395294400545 0 1 5 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 433912580385 0 1 5 4 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 167488527532065 0 1 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 167127750561825 0 1 5 4 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 167265190608945 0 9 1 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_1 G r1_9) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e14 G with r1_6|b1_6
                              · rcases e3 G with r0_5|b0_5
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 7251871137825 0 1 5 4 6 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 167125841162865 0 2 3 6 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 169476193945360 1 9 8 7 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                                · exact Or.inr (fast10 94845773903905 0 1 8 9 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 9522785908240 1 6 7 5 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 88251387377185 0 1 8 9 11 2 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 149096035018000 1 7 5 4 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
              · exact Or.inr (fast10 94848037822720 2 3 8 9 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 167471347925025 0 1 5 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 186333990887680 2 3 6 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
          · rcases e14 G with r1_6|b1_6
            · rcases e52 G with r7_8|b7_8
              · rcases e51 G with r6_11|b6_11
                · rcases e15 G with r1_7|b1_7
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 148732187246625 0 1 5 9 8 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                    · exact Or.inr (fast10 186105233573665 0 1 8 9 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 176575505331745 0 1 7 5 4 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 175937051575585 0 1 8 3 2 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 185831429408545 0 1 8 7 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 185818594838305 0 1 6 7 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 88251285571105 0 1 8 9 11 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_2 G b2_11) b2_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 92786453520640 2 3 8 10 11 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))

theorem b910_16 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (_b3_8 : G.blue 3 8) (r7_10 : G.red 7 10) (b2_11 : G.blue 2 11) (b3_10 : G.blue 3 10) (b3_11 : G.blue 3 11) (b0_9 : G.blue 0 9) (r1_10 : G.red 1 10) (r5_7 : G.red 5 7) (b3_6 : G.blue 3 6) (r5_10 : G.red 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · exact Or.inl (fast9 4399492991265 0 1 5 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
  · rcases e52 G with r7_8|b7_8
    · rcases e33 G with r3_9|b3_9
      · exact Or.inl (fast9 4906198010145 0 1 5 10 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 581518493985 0 1 5 4 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 3334878857505 0 1 10 5 4 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_0 G r0_2))
          · rcases e19 G with r1_11|b1_11
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 151141310726160 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_1 G r1_10))
              · rcases e3 G with r0_5|b0_5
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 3300519151905 0 1 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 3806760271905 0 1 10 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 6821877645345 0 1 9 8 7 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 57176056334625 0 1 11 10 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 57215529910305 0 1 11 10 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 57176875206945 0 1 11 10 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                              · rcases e14 G with r1_6|b1_6
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 5499296166465 0 2 3 1 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 662842127905 0 1 3 6 7 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_2 G b2_7) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 149096618812705 0 1 6 7 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 167560690663440 1 4 6 7 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 3888110764065 0 1 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 149096937766945 0 1 4 3 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 186034231271680 2 8 9 5 4 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 167277256638480 1 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
                  · exact Or.inr (fast10 113473047069985 0 1 9 8 2 11 10 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_5 G) (b5_0 G b0_5))
            · rcases e23 G with r2_7|b2_7
              · rcases e44 G with r5_8|b5_8
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 113612625545505 0 1 5 8 9 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 113251932440865 0 1 5 4 6 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 3743069505825 0 1 10 4 5 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_0 G r0_2))
                        · rcases e56 G with r8_10|b8_10
                          · exact Or.inl (fast9 3317985315105 0 1 10 8 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                          · exact Or.inr (fast10 57883284239905 0 1 11 10 8 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_0 G b0_9))
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 3299700279585 0 1 10 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 57900460767265 0 1 11 10 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 113251932440865 0 1 5 4 6 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 3300519151905 0 1 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 53503825764385 0 1 11 6 7 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 53504110968865 0 1 11 3 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 57902433851425 0 1 11 10 3 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e19 G with r1_11|b1_11
      · rcases e10 G with r1_2|b1_2
        · rcases e31 G with r3_7|b3_7
          · exact Or.inl (fast9 3300519151905 0 1 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 75868040331825 0 2 1 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e41 G with r4_11|b4_11
              · rcases e51 G with r6_11|b6_11
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 3299700279585 0 1 10 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 94560016664865 0 1 5 4 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 482197539105 0 1 5 7 6 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 516557244705 0 1 5 7 6 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 106142688018465 0 1 5 7 6 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e17 G with r1_9|b1_9
                                · rcases e56 G with r8_10|b8_10
                                  · exact Or.inl (fast9 165225112469520 1 5 4 9 8 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_1 G r1_11))
                                  · rcases e15 G with r1_7|b1_7
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 167424102170640 1 5 4 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                                      · rcases e20 G with r2_4|b2_4
                                        · exact Or.inl (fast9 113250858961185 0 1 5 7 6 11 10 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_0 G r0_2))
                                        · rcases e9 G with r0_11|b0_11
                                          · exact Or.inl (fast9 165134921367585 0 1 9 4 5 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 185853806859265 0 5 4 2 3 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 132668117247265 0 1 7 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 225329120545 0 1 9 8 2 6 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 5126163224065 0 5 4 10 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 186179088974080 2 6 7 8 9 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_2 G b2_11))
                · exact Or.inr (fast10 106281232975105 0 5 4 3 2 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 71096860894465 0 5 4 11 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 76594416739105 0 1 2 11 10 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e22 G with r2_6|b2_6
        · rcases e45 G with r5_9|b5_9
          · rcases e40 G with r4_10|b4_10
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 3888647503905 0 1 10 4 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e47 G with r5_11|b5_11
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 75868319123745 0 1 5 11 10 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 3300237019425 0 1 10 4 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 53504561861665 0 1 11 2 3 5 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 53504677077025 0 1 11 5 4 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 57902719393825 0 1 11 10 4 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 94560016664865 0 1 5 4 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 3299731740705 0 1 10 7 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
              · exact Or.inr (fast10 53221243789345 0 1 11 4 5 9 8 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
        · exact Or.inr (fast10 57902719063585 0 1 11 10 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_17 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (r7_10 : G.red 7 10) (b2_11 : G.blue 2 11) (b3_10 : G.blue 3 10) (b3_11 : G.blue 3 11) (b0_9 : G.blue 0 9) (r1_10 : G.red 1 10) (r5_7 : G.red 5 7) (b3_6 : G.blue 3 6) (b5_10 : G.blue 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e25 G with r2_9|b2_9
    · exact Or.inl (fast9 580981754145 0 1 5 7 6 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
    · rcases e52 G with r7_8|b7_8
      · rcases e59 G with r9_11|b9_11
        · exact Or.inl (fast9 151141310726160 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_1 G r1_10))
        · rcases e12 G with r1_4|b1_4
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 508152744225 0 1 4 5 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
            · rcases e37 G with r4_7|b4_7
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 3299700279585 0 1 10 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · rcases e51 G with r6_11|b6_11
                  · rcases e2 G with r0_4|b0_4
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 150931177078800 1 4 5 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 113290587144225 0 1 5 4 6 11 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_0 G r0_8))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 95074269069345 0 1 7 6 11 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 73668981426465 0 1 10 11 6 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 111052939932225 0 2 3 1 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                                · exact Or.inr (fast10 149095501345825 0 1 3 2 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 132629471974945 0 1 7 6 3 2 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_0 G b0_9))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 151068079161360 1 4 5 7 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 113251932440865 0 1 5 4 6 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                          · exact Or.inr (fast10 93048473282305 0 4 5 10 11 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 132366607205665 0 1 8 3 2 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · rcases e15 G with r1_7|b1_7
                    · rcases e23 G with r2_7|b2_7
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 113273323391265 0 1 5 4 8 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 8132523985185 0 1 5 4 8 9 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e14 G with r1_6|b1_6
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 75867916568865 0 1 5 11 10 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167127649900065 0 1 5 4 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 444616411425 0 1 5 4 6 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_0 G r0_2))
                                    · rcases e17 G with r1_9|b1_9
                                      · exact Or.inl (fast9 224687261985 0 1 9 8 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e2 G with r0_4|b0_4
                                        · rcases e45 G with r5_9|b5_9
                                          · exact Or.inl (fast9 298621208865 0 1 5 9 8 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                          · rcases e5 G with r0_7|b0_7
                                            · rcases e55 G with r7_11|b7_11
                                              · exact Or.inl (fast9 73668628023585 0 1 10 11 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e39 G with r4_9|b4_9
                                                · exact Or.inl (fast9 434869078305 0 1 5 7 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                                · rcases e48 G with r6_8|b6_8
                                                  · exact Or.inl (fast9 26931071265 0 1 5 7 6 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                                  · exact Or.inr (fast10 113951195603200 2 3 8 6 7 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_2 G b2_9))
                                            · exact Or.inr (fast10 148643069842465 0 1 9 2 3 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 132147664540705 0 1 9 2 3 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 73668628023585 0 1 10 11 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 95246326204705 0 1 6 7 11 10 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_0 G b0_9))
                            · rcases e17 G with r1_9|b1_9
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 73669549623585 0 1 10 11 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 225224001825 0 1 9 8 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e14 G with r1_6|b1_6
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 225577404705 0 1 9 8 6 4 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 185969207107840 2 9 8 6 7 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
                                    · exact Or.inr (fast10 149159976189985 0 1 6 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e55 G with r7_11|b7_11
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 444616411425 0 1 5 4 6 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_0 G r0_2))
                                        · rcases e45 G with r5_9|b5_9
                                          · exact Or.inl (fast9 298621208865 0 1 5 9 8 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 129744674947665 0 2 4 5 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                            · rcases e31 G with r3_7|b3_7
                                              · exact Or.inl (fast9 94559082721905 0 2 3 7 11 10 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) (r4_0 G r0_4))
                                              · exact Or.inr (fast10 132311645036800 2 3 7 6 9 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                                      · exact Or.inr (fast10 167332101379105 0 1 9 2 3 4 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 94560034424865 0 1 4 5 11 10 7 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) r2_6 (r6_0 G r0_6))
                                          · rcases e14 G with r1_6|b1_6
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 508286929185 0 1 4 5 7 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
                                              · rcases e45 G with r5_9|b5_9
                                                · exact Or.inl (fast9 371401623585 0 1 4 5 9 8 7 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) r2_6 (r6_0 G r0_6))
                                                · rcases e1 G with r0_3|b0_3
                                                  · exact Or.inl (fast9 23206336545 0 1 5 4 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                                  · exact Or.inr (fast10 113457274396705 0 1 9 6 7 11 10 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 149159976189985 0 1 6 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 146680016216320 2 3 4 5 10 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                                      · exact Or.inr (fast10 167332101379105 0 1 9 2 3 4 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 132147664540705 0 1 9 2 3 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 148643069842465 0 1 9 2 3 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 434869078305 0 1 5 7 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 148724674535680 2 3 8 9 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                        · exact Or.inr (fast10 76592745775360 2 7 6 11 10 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_2 G b2_9))
                    · exact Or.inr (fast10 95246074546465 0 1 7 6 11 10 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 185969492312320 2 9 8 3 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
          · exact Or.inr (fast10 111776528303905 0 1 4 5 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e12 G with r1_4|b1_4
        · rcases e39 G with r4_9|b4_9
          · rcases e3 G with r0_5|b0_5
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 113548207521825 0 1 4 9 8 11 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_0 G r0_5))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 113612632031265 0 1 4 8 9 11 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_0 G r0_5))
                · rcases e28 G with r3_4|b3_4
                  · rcases e10 G with r1_2|b1_2
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 345872155425 0 1 2 3 9 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 414591566625 0 1 2 3 4 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 363052008225 0 1 2 8 9 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 57175953606945 0 1 11 10 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 57894162683425 0 1 11 10 3 2 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_0 G b0_9))
                        · exact Or.inr (fast10 113959491373345 0 1 6 7 8 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 76594416739105 0 1 2 11 10 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 185968955449600 2 9 8 7 6 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
            · exact Or.inr (fast10 74395395581185 0 5 10 11 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 186252389720320 2 3 6 7 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
        · exact Or.inr (fast10 6225676951585 0 1 4 5 10 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
  · rcases e19 G with r1_11|b1_11
    · rcases e53 G with r7_9|b7_9
      · rcases e4 G with r0_6|b0_6
        · rcases e10 G with r1_2|b1_2
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 57175953606945 0 1 11 10 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 345366872865 0 1 2 3 9 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 362546725665 0 1 2 8 9 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                · rcases e11 G with r1_3|b1_3
                  · rcases e23 G with r2_7|b2_7
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 111051907007265 0 1 2 7 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 53139104858145 0 1 11 8 9 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 94559888028225 0 2 3 1 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 57176843749665 0 1 11 10 6 4 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_0 G r0_2))
                            · exact Or.inr (fast10 76592255760385 0 4 5 11 10 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 186187428348160 2 7 6 3 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
                  · exact Or.inr (fast10 95283857339425 0 1 3 2 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 95283857343265 0 1 2 3 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 95283890893825 0 6 3 2 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 186187965210880 2 3 6 7 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
    · exact Or.inr (fast10 60099485258785 0 1 11 2 3 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_18 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (r7_10 : G.red 7 10) (b2_11 : G.blue 2 11) (b3_10 : G.blue 3 10) (b3_11 : G.blue 3 11) (b0_9 : G.blue 0 9) (r1_10 : G.red 1 10) (b5_7 : G.blue 5 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e41 G with r4_11|b4_11
  · rcases e14 G with r1_6|b1_6
    · rcases e31 G with r3_7|b3_7
      · exact Or.inl (fast9 94559882479905 0 1 5 4 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
      · rcases e22 G with r2_6|b2_6
        · exact Or.inl (fast9 94560016664865 0 1 5 4 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
        · rcases e39 G with r4_9|b4_9
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 113548351176720 1 5 4 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
            · rcases e12 G with r1_4|b1_4
              · rcases e3 G with r0_5|b0_5
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 75868030601505 0 1 4 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 129743791325745 0 2 1 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 149161328534305 0 1 2 6 7 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 149160793761025 0 5 7 6 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 141464684422945 0 1 4 5 7 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 186260690141440 2 6 7 5 4 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_2 G b2_11))
    · rcases e23 G with r2_7|b2_7
      · rcases e47 G with r5_11|b5_11
        · exact Or.inl (fast9 73669549623585 0 1 10 11 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
        · exact Or.inr (fast10 106280095090465 0 1 6 7 5 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 113976671241505 0 1 6 7 2 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
  · rcases e4 G with r0_6|b0_6
    · rcases e48 G with r6_8|b6_8
      · rcases e15 G with r1_7|b1_7
        · rcases e33 G with r3_9|b3_9
          · exact Or.inl (fast9 506893469985 0 1 5 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
          · rcases e14 G with r1_6|b1_6
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 132377672351760 1 5 4 6 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 7698885390945 0 2 3 4 5 1 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                · rcases e19 G with r1_11|b1_11
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 57755868072225 0 1 11 10 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 3299700279585 0 1 10 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 10267240169505 0 1 5 4 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
                          · rcases e56 G with r8_10|b8_10
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 10411879759905 0 1 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 7732639041825 0 1 5 4 6 7 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 150633166746225 0 2 3 6 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 186033947050240 2 8 9 4 5 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_2 G b2_11))
                                  · exact Or.inr (fast10 149096941953280 2 3 4 5 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 150633166746225 0 2 3 6 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5) r1_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 186333990887680 2 3 6 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 57201834101025 0 1 11 10 7 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 169476193941505 0 9 8 7 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169463932011265 0 9 2 3 6 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e52 G with r7_8|b7_8
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 3733517797665 0 1 10 7 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 53466059133985 0 1 11 2 3 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 53504562844705 0 1 11 2 3 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 53504141197345 0 1 11 4 5 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 123833626826785 0 1 6 7 5 4 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 106279775602465 0 1 7 5 4 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e25 G with r2_9|b2_9
        · rcases e11 G with r1_3|b1_3
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 8248035117345 0 1 5 4 6 7 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
            · exact Or.inr (fast10 179518736769280 2 3 10 9 8 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_2 G b2_11))
          · exact Or.inr (fast10 71096613548065 0 1 3 11 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 74395148427520 2 3 10 11 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
    · exact Or.inr (fast10 106279809156865 0 6 7 5 4 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_19 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (r7_10 : G.red 7 10) (b2_11 : G.blue 2 11) (b3_10 : G.blue 3 10) (b3_11 : G.blue 3 11) (b0_9 : G.blue 0 9) (b1_10 : G.blue 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e52 G with r7_8|b7_8
  · rcases e23 G with r2_7|b2_7
    · rcases e39 G with r4_9|b4_9
      · rcases e9 G with r0_11|b0_11
        · exact Or.inl (fast9 167497017065505 0 1 5 4 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 371383863585 0 1 5 4 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 363045718305 0 1 5 8 9 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
            · rcases e41 G with r4_11|b4_11
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 371249678625 0 1 5 4 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 74395108279585 0 1 10 11 2 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 109577509487905 0 1 10 3 2 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e44 G with r5_8|b5_8
        · rcases e22 G with r2_6|b2_6
          · rcases e3 G with r0_5|b0_5
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 113612625545505 0 1 5 8 9 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 298090770945 0 2 3 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57176074225185 0 1 11 10 7 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 223461411105 0 1 9 8 5 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 517899290145 0 1 5 4 6 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 75868033550625 0 1 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 23206332705 0 1 5 4 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 109577508504865 0 1 10 3 2 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 444616411425 0 1 5 4 6 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_0 G r0_2))
                          · exact Or.inr (fast10 74249935021345 0 1 10 11 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e43 G with r5_7|b5_7
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 225358186785 0 1 9 8 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 8132523985185 0 1 5 4 8 9 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 581518493985 0 1 5 4 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 75906688745505 0 1 5 11 10 7 6 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_0 G r0_8))
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 92359923009825 0 1 7 10 11 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 132603692733985 0 1 7 6 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e6 G with r0_8|b0_8
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 40893821985 0 1 3 2 6 4 5 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_0 G r0_8))
                                  · rcases e15 G with r1_7|b1_7
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 517899290145 0 1 5 4 6 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 40923059745 0 1 5 4 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 590376863265 0 1 5 4 6 2 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 74357029629985 0 1 10 11 5 4 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 123833378493985 0 1 7 6 3 2 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 109513083995425 0 1 10 3 2 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 105762115585825 0 1 9 4 5 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 74356462538785 0 1 10 11 3 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_0 G b0_9))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e47 G with r5_11|b5_11
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 92359923009825 0 1 7 10 11 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
                            · rcases e42 G with r5_6|b5_6
                              · rcases e2 G with r0_4|b0_4
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 94560018051585 0 2 3 5 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 74393136424225 0 1 10 11 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 123734585923105 0 1 7 6 3 2 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                              · exact Or.inr (fast10 74354600273185 0 1 10 11 2 3 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 109577508504865 0 1 10 3 2 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 4026086735905 0 1 10 3 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 74247110747425 0 1 10 11 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
          · rcases e47 G with r5_11|b5_11
            · rcases e15 G with r1_7|b1_7
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 581518493985 0 1 5 4 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 75868033550625 0 1 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e33 G with r3_9|b3_9
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 298909643265 0 2 3 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 74112496076065 0 1 10 11 2 9 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 18626349345 0 1 5 8 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 113612625545505 0 1 5 8 9 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 92398577713185 0 1 7 10 11 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_0 G r0_8))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e31 G with r3_7|b3_7
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 8286689820705 0 1 5 4 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 94559883462945 0 1 4 5 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e8 G with r0_10|b0_10
                                          · exact Or.inl (fast9 150634258379265 0 2 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                          · exact Or.inr (fast10 169904712140065 0 1 4 3 2 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 74320232211745 0 1 10 11 2 3 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 74395141825825 0 1 10 11 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 109369882592545 0 1 10 3 2 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 94559882479905 0 1 5 4 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 27704723745 0 1 6 4 5 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 130403847918625 0 1 6 2 3 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 74395108279585 0 1 10 11 2 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 3987718358305 0 1 10 3 2 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 113976419583265 0 1 7 6 2 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e14 G with r1_6|b1_6
              · rcases e6 G with r0_8|b0_8
                · rcases e38 G with r4_8|b4_8
                  · rcases e43 G with r5_7|b5_7
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 506862012705 0 1 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 19163089185 0 1 5 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 74395108279585 0 1 10 11 2 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 3987718358305 0 1 10 3 2 6 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 109577508504865 0 1 10 3 2 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 109513083995425 0 1 10 3 2 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 130429626176545 0 1 6 2 3 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 74384547603745 0 1 10 11 2 3 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_0 G b0_9))
    · rcases e30 G with r3_6|b3_6
      · rcases e38 G with r4_8|b4_8
        · exact Or.inl (fast9 23206332705 0 1 5 4 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 75868033550625 0 1 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 109577508504865 0 1 10 3 2 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 74394856621345 0 1 10 11 2 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_0 G b0_9))
  · rcases e30 G with r3_6|b3_6
    · rcases e47 G with r5_11|b5_11
      · exact Or.inl (fast9 75868033550625 0 1 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
      · rcases e40 G with r4_10|b4_10
        · exact Or.inl (fast9 5499289635105 0 1 5 4 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
        · exact Or.inr (fast10 109577506162465 0 1 10 4 5 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 74395393484065 0 1 10 11 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
end WildCycles.Offset
