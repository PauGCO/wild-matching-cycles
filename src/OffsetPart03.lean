import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_62 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (_b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (r9_11 : G.red 9 11) (_b1_10 : G.blue 1 10) (b4_8 : G.blue 4 8) (r7_9 : G.red 7 9) (r2_6 : G.red 2 6) (b5_8 : G.blue 5 8) (r5_11 : G.red 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · exact Or.inl (fast9 88375130556705 0 1 4 5 11 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
  · rcases e8 G with r0_10|b0_10
    · exact Or.inl (fast9 150634258379265 0 2 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
    · rcases e25 G with r2_9|b2_9
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 52778542401825 0 1 11 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
        · rcases e33 G with r3_9|b3_9
          · rcases e56 G with r8_10|b8_10
            · exact Or.inl (fast9 111274171572480 2 3 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6))
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 88238365028865 0 2 3 9 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e49 G with r6_9|b6_9
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 150908867846400 2 3 7 9 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e48 G with r6_8|b6_8
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 113870376280320 2 3 6 4 5 11 10 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_2 G r2_9))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 141245461574145 0 2 3 7 6 8 9 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_0 G r0_5))
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 132560749666560 2 3 7 6 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 123559037448705 0 2 3 6 7 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_9 r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 106034208475425 0 1 6 4 5 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 130105987956865 0 4 5 8 9 10 11 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11) b1_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 148870701187105 0 1 4 5 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 158626941968640 2 3 7 9 8 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11))
                                  · exact Or.inr (fast10 113838118880545 0 1 4 3 2 11 10 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 92979656597760 2 3 6 10 11 5 4 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 r7_9 (r9_2 G r2_9))
                              · exact Or.inr (fast10 57207362774305 0 1 11 10 2 3 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_7 (b7_0 G b0_7))
                            · exact Or.inr (fast10 8820407625505 0 1 4 5 8 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e32 G with r3_8|b3_8
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 95178492944640 2 3 4 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_2 G r2_9))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 70740413149440 2 4 5 11 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_2 G r2_6))
                              · exact Or.inr (fast10 57211807466785 0 1 11 10 2 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 5534757647905 0 1 4 5 10 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 7733779912225 0 1 5 4 3 2 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 6621384378145 0 1 4 5 8 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 57757266214945 0 1 11 10 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
          · rcases e27 G with r2_11|b2_11
            · rcases e23 G with r2_7|b2_7
              · rcases e30 G with r3_6|b3_6
                · rcases e56 G with r8_10|b8_10
                  · exact Or.inl (fast9 113902588535040 2 3 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 123733786571265 0 2 3 6 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 158618888904960 2 3 8 9 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 140944812149025 0 1 9 7 6 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 106070984106240 2 3 6 4 5 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 123559037448705 0 2 3 6 7 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_9 r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 106036456588065 0 1 2 4 5 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 169685571233665 0 4 5 8 9 3 2 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_0 G b0_10))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 74288024920320 2 3 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_2 G r2_9))
                                  · exact Or.inr (fast10 6015542321185 0 1 4 5 10 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 123559037448705 0 2 3 6 7 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_9 r9_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 57690010838305 0 1 11 10 2 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 57836035278625 0 1 11 10 5 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e54 G with r7_10|b7_10
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 123695937161505 0 1 7 6 4 5 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                    · exact Or.inr (fast10 11438380306465 0 1 7 6 3 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 11431462531105 0 1 4 5 8 9 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) b7_10 (b10_0 G b0_10))
              · rcases e50 G with r6_10|b6_10
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 92773223008545 0 1 6 10 11 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 11511645889825 0 1 6 7 2 3 9 8 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 11358192232225 0 1 4 8 9 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 169758586796065 0 1 4 5 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e35 G with r3_11|b3_11
        · rcases e1 G with r0_3|b0_3
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 123733786567425 0 3 2 6 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 140944812183585 0 1 9 7 6 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_0 G r0_3))
              · rcases e34 G with r3_10|b3_10
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 131942274404865 0 2 7 6 4 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 113249753532705 0 1 6 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 11438631945505 0 1 6 7 2 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 169687581394465 0 1 4 8 9 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 123146181380385 0 1 7 6 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e48 G with r6_8|b6_8
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 106069474156800 2 3 7 4 5 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                        · exact Or.inr (fast10 11502733269025 0 1 7 4 5 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 4916281234960 1 4 5 10 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                    · exact Or.inr (fast10 11511394227745 0 1 7 6 3 2 9 8 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_0 G b0_10))
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 52778542401825 0 1 11 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 57754430908705 0 1 11 10 5 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 169758586799905 0 1 4 5 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_63 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (_b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (r9_11 : G.red 9 11) (b1_10 : G.blue 1 10) (b4_8 : G.blue 4 8) (r7_9 : G.red 7 9) (r2_6 : G.red 2 6) (b5_8 : G.blue 5 8) (b5_11 : G.blue 5 11) (r0_3 : G.red 0 3) (r4_10 : G.red 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · exact Or.inl (fast9 130330850042625 0 3 2 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
  · rcases e17 G with r1_9|b1_9
    · exact Or.inl (fast9 76072578619425 0 1 9 11 10 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
    · rcases e3 G with r0_5|b0_5
      · exact Or.inl (fast9 113594378760705 0 2 3 7 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
      · rcases e25 G with r2_9|b2_9
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 57176584718625 0 1 11 10 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 92773172873505 0 1 4 10 11 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 94835428500225 0 3 2 9 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e50 G with r6_10|b6_10
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 94848027759105 0 2 8 9 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 149053423100160 2 3 7 6 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                      · rcases e35 G with r3_11|b3_11
                        · rcases e34 G with r3_10|b3_10
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 132354584646945 0 1 7 6 2 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 111534012637440 2 3 5 4 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 149053703074305 0 2 3 7 6 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 111531761375265 0 1 6 4 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 726443325505 0 7 6 1 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 88687658432545 0 1 7 6 11 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 129758100739105 0 1 8 2 3 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 113265426322465 0 1 8 2 3 11 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 3327144593185 0 1 10 5 4 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 132167575601185 0 1 9 8 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
        · rcases e35 G with r3_11|b3_11
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 123559028689185 0 1 4 6 7 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e34 G with r3_10|b3_10
              · rcases e5 G with r0_7|b0_7
                · rcases e28 G with r3_4|b3_4
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 53052879374625 0 1 11 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 111534009496065 0 2 3 4 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 111568486674945 0 2 3 4 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 130294548345345 0 2 3 5 4 10 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_0 G r0_7))
                          · exact Or.inr (fast10 517984179745 0 1 4 5 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 74328709691425 0 1 10 11 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e30 G with r3_6|b3_6
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 111534012637440 2 3 5 4 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 132376059482625 0 2 7 6 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                        · exact Or.inr (fast10 74249789638945 0 1 10 11 5 4 8 9 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 518235837985 0 1 4 5 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 436631471905 0 1 4 5 8 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 95219429373985 0 1 4 5 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 113498814764065 0 1 9 2 3 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_0 G b0_8))

theorem b910_64 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (r9_11 : G.red 9 11) (b1_10 : G.blue 1 10) (b4_8 : G.blue 4 8) (r7_9 : G.red 7 9) (r2_6 : G.red 2 6) (b5_8 : G.blue 5 8) (b5_11 : G.blue 5 11) (r0_3 : G.red 0 3) (b4_10 : G.blue 4 10) (r0_9 : G.red 0 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · rcases e12 G with r1_4|b1_4
    · exact Or.inl (fast9 149052612371745 0 1 4 6 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
    · rcases e3 G with r0_5|b0_5
      · exact Or.inl (fast9 74012614467585 0 3 10 11 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
      · rcases e55 G with r7_11|b7_11
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 131943093277185 0 2 5 4 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 130363045205025 0 1 6 2 3 10 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_0 G r0_9))
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 132376311140865 0 2 6 7 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 92979180614145 0 2 3 10 11 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 167560694136865 0 1 6 7 8 9 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
        · rcases e49 G with r6_9|b6_9
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 149053954351905 0 1 2 6 7 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
            · rcases e48 G with r6_8|b6_8
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 53074890623265 0 1 11 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 132376059482625 0 2 7 6 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 113594419153185 0 1 6 7 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e25 G with r2_9|b2_9
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 149053417481505 0 1 7 6 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 76074474039585 0 1 9 11 10 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e29 G with r3_5|b3_5
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 289214534145 0 2 8 9 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 132166355322145 0 1 9 8 2 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 169477267547920 1 9 8 4 5 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_1 G b1_10))
                          · exact Or.inr (fast10 132230779831585 0 1 8 9 2 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 131955901941025 0 1 8 3 2 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 167495145571105 0 1 2 3 9 8 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
              · rcases e29 G with r3_5|b3_5
                · rcases e39 G with r4_9|b4_9
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 53053416114465 0 1 11 9 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 92773844201985 0 2 3 10 11 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 151115827257600 2 3 5 4 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_2 G r2_10))
                        · exact Or.inr (fast10 92396178572065 0 1 2 10 11 5 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 150931436142625 0 1 4 9 8 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                · exact Or.inr (fast10 169352829940240 1 2 3 5 4 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
          · exact Or.inr (fast10 150995860652065 0 1 4 8 9 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
  · rcases e9 G with r0_11|b0_11
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 158881414456065 0 3 2 5 4 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
      · rcases e55 G with r7_11|b7_11
        · rcases e56 G with r8_10|b8_10
          · exact Or.inl (fast9 167569558348545 0 3 2 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e45 G with r5_9|b5_9
            · exact Or.inl (fast9 158880595587585 0 2 3 7 6 4 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_0 G r0_11))
            · rcases e2 G with r0_4|b0_4
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 158881414459905 0 2 3 5 4 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 105915907384065 0 3 2 8 9 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 74038911209985 0 2 10 11 9 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 158910400972065 0 1 7 3 2 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 167496325804545 0 2 3 7 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 158838711923745 0 1 3 2 6 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 131961417179920 1 3 2 8 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e8 G with r0_10|b0_10
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 105915907387905 0 2 3 8 9 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e4 G with r0_6|b0_6
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 150635041481985 0 5 4 6 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 151115790308385 0 1 6 2 3 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e23 G with r2_7|b2_7
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 151141308441345 0 3 2 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 8818703037985 0 1 6 7 8 2 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 8827292968225 0 1 6 7 2 3 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 151141308441345 0 3 2 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 5534505002785 0 1 5 4 10 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 6621131733025 0 1 5 4 8 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e15 G with r1_7|b1_7
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 158910367425825 0 1 7 6 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                              · rcases e43 G with r5_7|b5_7
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 149053451027745 0 1 7 3 2 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 654787814145 0 3 2 6 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 619385816865 0 1 7 5 4 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 11439799555105 0 1 5 2 3 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                                · rcases e35 G with r3_11|b3_11
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 70576916485665 0 1 9 11 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 11220156454945 0 1 9 8 6 7 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169351721289505 0 1 5 7 6 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 11017472538145 0 1 7 6 8 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 11018574272545 0 1 5 4 8 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 5534756661025 0 1 5 4 10 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
              · rcases e48 G with r6_8|b6_8
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 53430584366625 0 1 11 7 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 57763023181345 0 1 11 10 3 2 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                · rcases e11 G with r1_3|b1_3
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 149054239552545 0 1 3 2 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                    · exact Or.inr (fast10 6611374077985 0 1 8 6 7 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e5 G with r0_7|b0_7
                      · rcases e41 G with r4_11|b4_11
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 158692180239105 0 3 2 8 9 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 151066892710945 0 1 3 2 8 9 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                        · exact Or.inr (fast10 167568154965025 0 1 3 2 5 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                      · exact Or.inr (fast10 7733782131745 0 1 3 2 5 4 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 581273531425 0 1 3 2 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
        · rcases e14 G with r1_6|b1_6
          · rcases e48 G with r6_8|b6_8
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 149053669135905 0 1 6 7 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
              · rcases e25 G with r2_9|b2_9
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 149054206006305 0 1 6 2 3 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                  · rcases e56 G with r8_10|b8_10
                    · exact Or.inl (fast9 111548940982305 0 1 6 8 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 158879486076705 0 1 6 4 5 3 2 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 r9_11 (r11_0 G r0_11))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e49 G with r6_9|b6_9
                          · rcases e5 G with r0_7|b0_7
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 620141770785 0 1 6 4 5 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 414788650785 0 1 6 4 5 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 151115790308385 0 1 6 2 3 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 92773759878945 0 1 6 10 11 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                                      · rcases e15 G with r1_7|b1_7
                                        · exact Or.inl (fast9 158910400972065 0 1 7 3 2 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 158692112627745 0 1 6 8 9 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_0 G r0_11))
                                          · exact Or.inr (fast10 92402522617360 1 7 6 10 11 2 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_1 G b1_8))
                                    · exact Or.inr (fast10 11010556851745 0 1 8 4 5 2 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 167141342213665 0 1 8 4 5 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                          · exact Or.inr (fast10 111714114749200 1 5 2 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
                        · exact Or.inr (fast10 8811567150625 0 1 8 4 5 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · rcases e4 G with r0_6|b0_6
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 158910400972065 0 1 7 3 2 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 167489231353360 1 5 4 8 9 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
                  · exact Or.inr (fast10 148797433841185 0 1 5 8 9 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
            · rcases e39 G with r4_9|b4_9
              · rcases e11 G with r1_3|b1_3
                · rcases e25 G with r2_9|b2_9
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 482740810785 0 1 3 2 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 113264002369825 0 1 8 6 7 11 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_0 G b0_5))
                  · exact Or.inr (fast10 109579519402240 2 3 10 4 5 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
                · exact Or.inr (fast10 169352829936400 1 3 2 5 4 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
              · exact Or.inr (fast10 74248553570560 2 3 10 11 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
          · exact Or.inr (fast10 75910099855120 1 6 7 11 10 3 2 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_1 G b1_8))
    · rcases e25 G with r2_9|b2_9
      · rcases e20 G with r2_4|b2_4
        · rcases e54 G with r7_10|b7_10
          · exact Or.inl (fast9 149054239810305 0 3 2 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
          · rcases e49 G with r6_9|b6_9
            · rcases e17 G with r1_9|b1_9
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 207896466465 0 1 9 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 207575607585 0 1 9 6 7 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 208111241505 0 1 9 6 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 225603654945 0 1 9 8 2 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 414251780385 0 1 6 4 5 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 92773223008545 0 1 6 10 11 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 185832369574945 0 1 8 2 3 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185844364248865 0 1 6 7 5 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 225603654945 0 1 9 8 2 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                        · exact Or.inr (fast10 185845502985505 0 1 5 3 2 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 185836342642465 0 1 5 8 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e48 G with r6_8|b6_8
                · rcases e24 G with r2_8|b2_8
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 53052879378465 0 1 11 9 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151141056786945 0 2 3 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 653714073345 0 3 7 6 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 186040810047265 0 1 9 8 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 183841790125345 0 1 9 8 2 3 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 183843484598305 0 1 9 8 6 7 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 186253525123105 0 1 5 4 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e45 G with r5_9|b5_9
          · rcases e15 G with r1_7|b1_7
            · exact Or.inl (fast9 619390125345 0 1 7 3 2 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 208142698785 0 1 9 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 186040809064225 0 1 9 8 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186113821411105 0 1 5 9 8 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186251260233505 0 1 5 4 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_65 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (r9_11 : G.red 9 11) (b1_10 : G.blue 1 10) (b4_8 : G.blue 4 8) (r7_9 : G.red 7 9) (r2_6 : G.red 2 6) (b5_8 : G.blue 5 8) (b5_11 : G.blue 5 11) (r0_3 : G.red 0 3) (b4_10 : G.blue 4 10) (b0_9 : G.blue 0 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · rcases e14 G with r1_6|b1_6
    · rcases e27 G with r2_11|b2_11
      · rcases e56 G with r8_10|b8_10
        · exact Or.inl (fast9 148804561013025 0 1 6 7 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
        · rcases e45 G with r5_9|b5_9
          · exact Or.inl (fast9 414251780385 0 1 6 4 5 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 141245418592545 0 1 6 7 3 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e20 G with r2_4|b2_4
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 590340187425 0 1 6 4 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 113594419157025 0 1 6 7 9 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 105897838221345 0 1 6 7 9 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                    · exact Or.inr (fast10 95283852904225 0 1 5 4 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 76592155363105 0 1 5 11 10 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e32 G with r3_8|b3_8
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 151115790308385 0 1 6 2 3 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_9 r9_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e29 G with r3_5|b3_5
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 111566120850465 0 1 6 2 10 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 582292365345 0 1 6 4 5 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                · rcases e30 G with r3_6|b3_6
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 92773223008545 0 1 6 10 11 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 515451939105 0 1 6 4 5 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                        · exact Or.inr (fast10 131965708928545 0 1 5 4 8 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 169758585813025 0 1 5 4 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 111053513197345 0 1 5 4 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 113975550821665 0 1 5 3 2 11 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 111776527320865 0 1 5 4 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e54 G with r7_10|b7_10
      · rcases e43 G with r5_7|b5_7
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 123558965774625 0 1 4 5 7 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_9 r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 111567194591745 0 2 6 7 10 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
            · rcases e20 G with r2_4|b2_4
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 53052785006625 0 1 11 9 7 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 148435767693825 0 2 5 4 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                  · exact Or.inr (fast10 93084832728865 0 1 4 10 11 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 76592155363105 0 1 5 11 10 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 113976676974625 0 1 6 7 5 11 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 111777655816225 0 1 6 7 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
  · rcases e24 G with r2_8|b2_8
    · rcases e21 G with r2_5|b2_5
      · rcases e4 G with r0_6|b0_6
        · rcases e10 G with r1_2|b1_2
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 53052887730465 0 1 11 9 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
            · rcases e26 G with r2_10|b2_10
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 106036455605025 0 1 2 5 4 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 92773306897185 0 1 2 10 11 9 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 297316910625 0 1 7 9 8 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                    · exact Or.inr (fast10 106279847022625 0 1 7 6 3 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 109577508508705 0 1 10 2 3 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 95283858326305 0 1 2 3 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e23 G with r2_7|b2_7
          · rcases e55 G with r7_11|b7_11
            · rcases e10 G with r1_2|b1_2
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 105915906822945 0 1 2 8 9 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                · rcases e15 G with r1_7|b1_7
                  · rcases e26 G with r2_10|b2_10
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 106069921665825 0 1 2 6 7 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 362932507425 0 1 2 8 9 4 5 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_0 G r0_3))
                          · exact Or.inr (fast10 148722006986785 0 1 8 9 4 5 10 11 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 94573477445665 0 1 8 3 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 113262755878945 0 1 8 4 5 11 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 106279846039585 0 1 7 6 3 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 95283858326305 0 1 2 3 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 76592998514785 0 6 7 11 10 1 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 111053261535265 0 1 5 4 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 113975550825505 0 1 5 2 3 11 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 111776527317025 0 1 5 4 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_66 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (r9_11 : G.red 9 11) (b1_10 : G.blue 1 10) (b4_8 : G.blue 4 8) (r7_9 : G.red 7 9) (r2_6 : G.red 2 6) (_b5_8 : G.blue 5 8) (b5_11 : G.blue 5 11) (b0_3 : G.blue 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · rcases e25 G with r2_9|b2_9
    · rcases e27 G with r2_11|b2_11
      · rcases e45 G with r5_9|b5_9
        · exact Or.inl (fast9 167401573720320 2 3 7 9 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_2 G r2_11))
        · rcases e20 G with r2_4|b2_4
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 130331940237825 0 2 3 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 76074440493345 0 1 9 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e54 G with r7_10|b7_10
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 149054242955520 2 3 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 92802298487040 2 3 7 10 11 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_2 G r2_4))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e55 G with r7_11|b7_11
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 94559201145345 0 2 3 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 130293537376545 0 1 4 6 7 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e24 G with r2_8|b2_8
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 149053455540480 2 3 7 5 4 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 130331906822400 2 4 6 7 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                                  · exact Or.inr (fast10 150858133184545 0 1 9 8 6 7 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 149053455540480 2 3 7 5 4 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                                · exact Or.inr (fast10 73703372138785 0 1 10 11 5 7 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 132166437609505 0 1 9 8 6 7 11 10 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_0 G b0_3))
                      · exact Or.inr (fast10 234197723425 0 1 9 5 4 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                · rcases e48 G with r6_8|b6_8
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 148731329061120 2 3 7 9 8 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 94833810612480 2 3 7 9 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                      · exact Or.inr (fast10 113473044719905 0 1 9 8 4 11 10 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 94833810612480 2 3 7 9 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                    · exact Or.inr (fast10 129756674697505 0 1 8 6 7 10 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 74109666502945 0 1 10 11 5 9 8 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
      · rcases e17 G with r1_9|b1_9
        · exact Or.inl (fast9 76074440493345 0 1 9 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
        · exact Or.inr (fast10 148657414711585 0 1 9 8 4 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
    · exact Or.inr (fast10 74247105325345 0 1 10 11 5 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
  · rcases e23 G with r2_7|b2_7
    · rcases e26 G with r2_10|b2_10
      · rcases e52 G with r7_8|b7_8
        · rcases e20 G with r2_4|b2_4
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 53074639456545 0 1 11 9 8 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 151141279269120 2 6 4 5 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
              · rcases e33 G with r3_9|b3_9
                · rcases e7 G with r0_9|b0_9
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 654781408545 0 1 4 6 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 298090770945 0 2 3 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 151068008935680 2 4 6 7 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_2 G r2_10))
                        · exact Or.inr (fast10 167140385923105 0 1 8 4 5 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                  · exact Or.inr (fast10 57902156480545 0 1 11 10 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 3952785989665 0 1 10 6 7 5 4 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
          · rcases e7 G with r0_9|b0_9
            · rcases e15 G with r1_7|b1_7
              · rcases e49 G with r6_9|b6_9
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 619390125345 0 1 7 3 2 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 74109666502945 0 1 10 11 5 9 8 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 6884924369185 0 1 8 9 6 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 111051554728225 0 1 7 6 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 113975552648065 0 3 2 4 5 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10) b1_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e21 G with r2_5|b2_5
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 151115540947200 2 5 4 6 7 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_9 r9_11 (r11_10 G) (r10_2 G r2_10))
            · exact Or.inr (fast10 76521120243745 0 1 5 11 10 6 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
          · exact Or.inr (fast10 129756423039265 0 1 8 7 6 10 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
      · rcases e17 G with r1_9|b1_9
        · rcases e52 G with r7_8|b7_8
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 224821446945 0 1 9 8 7 5 4 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_0 G r0_2))
            · exact Or.inr (fast10 8810711525665 0 1 8 4 5 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 8819299363105 0 1 5 4 8 7 6 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 132164740294945 0 1 9 8 4 5 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
    · exact Or.inr (fast10 6612225141025 0 1 8 4 5 10 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))

theorem b910_67 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (r9_11 : G.red 9 11) (b1_10 : G.blue 1 10) (b4_8 : G.blue 4 8) (r7_9 : G.red 7 9) (b2_6 : G.blue 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · rcases e5 G with r0_7|b0_7
    · rcases e33 G with r3_9|b3_9
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 298909643265 0 2 3 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 94835428504065 0 2 3 9 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e55 G with r7_11|b7_11
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 123559028689185 0 1 4 6 7 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_9 r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 88237546156545 0 2 3 9 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e52 G with r7_8|b7_8
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 53074648899840 2 3 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 123580218116385 0 1 6 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e34 G with r3_10|b3_10
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 113457013754145 0 1 9 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                            · rcases e32 G with r3_8|b3_8
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 363334152705 0 2 3 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 53284773595425 0 1 11 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e29 G with r3_5|b3_5
                                      · exact Or.inl (fast9 131943916450305 0 2 3 5 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 132304689181185 0 2 3 8 9 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 186032288458000 1 8 9 6 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 92910712273185 0 1 3 10 11 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 9085846619425 0 1 8 9 2 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 7324337382160 1 3 2 6 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                              · rcases e54 G with r7_10|b7_10
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 92361502175745 0 2 3 10 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                  · exact Or.inr (fast10 11147428840720 1 9 8 3 2 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_1 G b1_10))
                                · exact Or.inr (fast10 8810968728865 0 1 8 3 2 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e7 G with r0_9|b0_9
                              · rcases e57 G with r8_11|b8_11
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 654819275265 0 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 123799580197665 0 1 2 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 123799295373825 0 2 3 7 6 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e17 G with r1_9|b1_9
                                        · exact Or.inl (fast9 123370083485985 0 1 9 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 113473046808865 0 1 9 8 4 11 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_0 G b0_5))
                                · exact Or.inr (fast10 129776793244705 0 1 6 2 3 10 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 7322978440225 0 1 6 2 3 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 7112527270945 0 1 6 2 3 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e32 G with r3_8|b3_8
                          · rcases e7 G with r0_9|b0_9
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 132582469558305 0 1 6 7 8 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 141357129019905 0 2 3 7 6 4 5 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 654819275265 0 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 92596810582305 0 1 9 10 11 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 169475254282000 1 9 8 4 5 3 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_1 G b1_10))
                            · exact Or.inr (fast10 74393220285985 0 1 10 11 6 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 131954391991585 0 1 8 3 2 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                        · rcases e29 G with r3_5|b3_5
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 654819275265 0 2 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 74393220285985 0 1 10 11 6 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 111338565179425 0 1 8 9 10 11 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_0 G b0_5))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e11 G with r1_3|b1_3
                      · rcases e27 G with r2_11|b2_11
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 88405862003745 0 1 3 2 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 140739472603425 0 1 3 5 4 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e7 G with r0_9|b0_9
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 87963487122465 0 1 3 2 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 88581134103585 0 1 3 2 11 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 298091517985 0 1 4 9 8 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_0 G b0_5))
                                · exact Or.inr (fast10 728118810145 0 1 4 5 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 73690492475425 0 1 10 11 8 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_0 G b0_5))
                        · exact Or.inr (fast10 131955448940065 0 1 8 7 6 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 92773844201985 0 2 3 10 11 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 581526172705 0 1 3 2 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 8810146657825 0 1 8 7 6 2 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
            · rcases e29 G with r3_5|b3_5
              · rcases e32 G with r3_8|b3_8
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 225895207425 0 2 9 8 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · exact Or.inr (fast10 169687835149840 1 5 4 8 9 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 169344237786640 1 5 4 8 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
              · exact Or.inr (fast10 169335649949200 1 8 4 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
      · rcases e54 G with r7_10|b7_10
        · rcases e4 G with r0_6|b0_6
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 370599801345 0 2 3 7 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
            · rcases e15 G with r1_7|b1_7
              · rcases e51 G with r6_11|b6_11
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 88404184303905 0 1 7 6 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 111051875561985 0 2 3 7 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e55 G with r7_11|b7_11
                      · rcases e50 G with r6_10|b6_10
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 141245250815265 0 1 7 3 2 8 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_0 G r0_6))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 129743261567265 0 1 7 4 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 290038830625 0 1 8 9 3 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 3814009169185 0 1 10 6 2 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 150647968122145 0 1 8 3 2 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                · exact Or.inr (fast10 169685704468240 1 5 4 8 9 3 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_1 G b1_10))
              · exact Or.inr (fast10 11438095094800 1 7 6 2 3 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_1 G b1_10))
          · exact Or.inr (fast10 3805513353505 0 1 10 5 4 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 11358445987600 1 5 4 8 9 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_1 G b1_10))
    · rcases e32 G with r3_8|b3_8
      · rcases e27 G with r2_11|b2_11
        · rcases e34 G with r3_10|b3_10
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 148435479259425 0 1 4 6 7 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e25 G with r2_9|b2_9
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 158910374027520 2 3 7 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_2 G r2_11))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 362515280385 0 2 3 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 158618888904960 2 3 8 9 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 141245418592545 0 1 6 7 3 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 167264085438720 2 9 7 6 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e56 G with r8_10|b8_10
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 113903405441280 2 3 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                              · exact Or.inr (fast10 75869144184865 0 1 4 11 10 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 92374703306785 0 1 8 10 11 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 436631468065 0 1 4 5 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 3808180897825 0 1 10 5 4 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 6612795553825 0 1 8 4 5 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 129758097836065 0 1 8 4 5 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 3327144589345 0 1 10 5 4 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
  · rcases e6 G with r0_8|b0_8
    · rcases e15 G with r1_7|b1_7
      · rcases e49 G with r6_9|b6_9
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 589607350785 0 2 3 7 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
          · exact Or.inr (fast10 169334827878160 1 8 4 5 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
        · exact Or.inr (fast10 169685670922000 1 5 4 8 9 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
      · exact Or.inr (fast10 113293243536400 1 7 6 2 3 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_1 G b1_8))
    · rcases e52 G with r7_8|b7_8
      · rcases e14 G with r1_6|b1_6
        · rcases e33 G with r3_9|b3_9
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 482702821665 0 1 6 4 5 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 169334827878160 1 8 4 5 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 70740040780065 0 1 6 11 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 93020505540385 0 1 5 10 11 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 113292706665505 0 1 6 2 3 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_0 G b0_8))
      · exact Or.inr (fast10 92404479715105 0 1 5 10 11 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_0 G b0_8))

theorem b910_68 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (r9_11 : G.red 9 11) (b1_10 : G.blue 1 10) (b4_8 : G.blue 4 8) (b7_9 : G.blue 7 9) (r0_11 : G.red 0 11) (r2_6 : G.red 2 6) (r0_3 : G.red 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e44 G with r5_8|b5_8
  · exact Or.inl (fast9 158909568721665 0 3 2 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
  · rcases e45 G with r5_9|b5_9
    · exact Or.inl (fast9 158880595587585 0 2 3 7 6 4 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_0 G r0_11))
    · rcases e2 G with r0_4|b0_4
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 158910619211265 0 4 6 7 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
        · rcases e34 G with r3_10|b3_10
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 132376311140865 0 2 6 7 8 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
            · rcases e27 G with r2_11|b2_11
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 130331906691585 0 2 6 7 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 70576916489505 0 1 9 11 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 92360965435905 0 2 3 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 167127465357825 0 2 5 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 129743505150465 0 2 6 7 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e11 G with r1_3|b1_3
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 88403446674465 0 1 3 2 11 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 92360990602785 0 1 3 10 11 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 150633198204705 0 1 3 5 4 6 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_2 G r2_6) r2_11 (r11_10 G) (r10_0 G r0_10))
                                        · exact Or.inr (fast10 169557885386785 0 1 9 7 6 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 73712532481825 0 1 10 11 5 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 111051874578945 0 2 3 7 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 169687304381200 1 3 2 8 9 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_1 G b1_10))
                                  · exact Or.inr (fast10 113913275364385 0 1 3 2 5 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 250274735905 0 1 9 7 6 3 2 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 74330858870305 0 1 10 11 3 2 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 b5_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 113499972370465 0 1 9 7 6 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_0 G b0_8))
              · rcases e30 G with r3_6|b3_6
                · rcases e14 G with r1_6|b1_6
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 129742431409185 0 1 6 2 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 130292178834465 0 1 6 2 3 10 11 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_0 G r0_4))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 130330832950305 0 1 6 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 113610525280545 0 1 6 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 74193569185825 0 1 10 11 5 4 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) b6_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 74328711914785 0 1 10 11 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 92941384156705 0 1 5 10 11 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151141023240705 0 2 6 7 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 167127465357825 0 2 5 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 169347397322785 0 1 6 7 8 4 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 74249685460240 1 5 10 11 2 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6))
                · exact Or.inr (fast10 169343415711760 1 5 4 8 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
          · rcases e51 G with r6_11|b6_11
            · rcases e41 G with r4_11|b4_11
              · rcases e14 G with r1_6|b1_6
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 141244345439265 0 1 6 2 3 8 9 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_0 G r0_4))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 158911155950625 0 1 6 2 3 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 148435731305505 0 1 6 2 3 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 123734870864385 0 2 3 7 6 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                            · rcases e42 G with r5_6|b5_6
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 113249752553505 0 1 6 5 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 158331876767265 0 1 6 5 4 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 158331125121825 0 1 2 3 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_0 G r0_11))
                                      · exact Or.inr (fast10 92875994509840 1 2 3 10 11 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))
                                    · exact Or.inr (fast10 74192716890145 0 1 10 11 7 6 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_0 G b0_8))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 141219649377825 0 1 6 7 3 2 9 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 r9_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                · exact Or.inr (fast10 7259907192865 0 1 5 6 7 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 8820154988065 0 1 5 4 8 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e50 G with r6_10|b6_10
                          · rcases e55 G with r7_11|b7_11
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 158331877750305 0 1 6 4 5 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 105555050203425 0 1 6 5 4 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 11211029059600 1 8 9 7 6 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_1 G b1_10))
                            · exact Or.inr (fast10 169833746617360 1 5 4 2 3 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_1 G b1_10))
                          · exact Or.inr (fast10 11504223212560 1 5 4 2 3 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_1 G b1_10))
                        · exact Or.inr (fast10 582407709985 0 1 5 4 2 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                · rcases e21 G with r2_5|b2_5
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 158911192891905 0 2 5 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150633972180225 0 3 7 6 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 52778828600865 0 1 11 4 5 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e29 G with r3_5|b3_5
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 158909600182785 0 2 3 5 4 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 141357697213185 0 3 2 4 5 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 57891874166305 0 1 11 10 3 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 11365617010465 0 1 6 7 9 8 2 3 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 11017721976865 0 1 6 7 8 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 11026310797345 0 1 6 7 5 4 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 11292315654160 1 6 7 9 8 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_1 G b1_10))
              · rcases e4 G with r0_6|b0_6
                · rcases e42 G with r5_6|b5_6
                  · rcases e7 G with r0_9|b0_9
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 149053703074305 0 2 3 7 6 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 105914019951105 0 2 3 8 9 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e23 G with r2_7|b2_7
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 132376411779585 0 2 3 7 8 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 149053987898145 0 1 2 3 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 94559200162305 0 2 3 7 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 132303794287120 1 2 3 8 9 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5))
                            · exact Or.inr (fast10 76529877083920 1 5 4 11 10 3 2 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_1 G b1_8))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 141357376235265 0 4 5 6 7 3 2 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_0 G r0_9))
                            · exact Or.inr (fast10 186244685635840 2 3 8 4 5 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
                    · exact Or.inr (fast10 95283852900385 0 1 5 4 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 74330975576320 2 3 10 11 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
                · exact Or.inr (fast10 4980453955105 0 1 5 10 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 74192968556800 2 3 10 11 6 7 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_2 G b2_8))
      · rcases e51 G with r6_11|b6_11
        · rcases e50 G with r6_10|b6_10
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 94848027759105 0 2 8 9 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
            · rcases e34 G with r3_10|b3_10
              · rcases e55 G with r7_11|b7_11
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 78272926877985 0 1 9 11 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 113251107178785 0 1 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 130331940237825 0 2 3 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e14 G with r1_6|b1_6
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 158911155950625 0 1 6 2 3 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 158331877750305 0 1 6 4 5 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                              · rcases e35 G with r3_11|b3_11
                                · rcases e56 G with r8_10|b8_10
                                  · exact Or.inl (fast9 165506615104545 0 1 6 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                  · rcases e41 G with r4_11|b4_11
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 158331343229985 0 1 6 2 3 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 123146973238305 0 1 6 2 3 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 87962062063905 0 1 6 7 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e27 G with r2_11|b2_11
                                            · rcases e48 G with r6_8|b6_8
                                              · exact Or.inl (fast9 105915822934305 0 1 6 8 9 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 233095989025 0 1 9 7 6 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 111274022831905 0 1 9 8 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 158331877746465 0 1 6 4 5 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 74330858129185 0 1 10 11 4 5 2 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) b2_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 167349113742625 0 1 9 8 2 3 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                · exact Or.inr (fast10 132164743750945 0 1 9 8 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 167126646485505 0 2 7 6 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e35 G with r3_11|b3_11
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 52777723529505 0 1 11 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 93022669897825 0 4 5 10 11 1 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 111714251245345 0 1 4 5 10 11 2 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) b2_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 93022552352545 0 1 5 10 11 3 2 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 370501388065 0 1 6 7 9 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 388279535905 0 1 4 5 9 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_0 G b0_8))
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 167127465357825 0 2 5 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 74111012964385 0 1 10 11 7 9 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) (b4_0 G b0_4))
              · rcases e19 G with r1_11|b1_11
                · rcases e23 G with r2_7|b2_7
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 52778510948385 0 1 11 6 4 5 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                    · exact Or.inr (fast10 3807498618145 0 1 10 3 2 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 9085208131105 0 1 8 9 7 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 57754435343905 0 1 11 10 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
          · rcases e47 G with r5_11|b5_11
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 158331126104865 0 1 2 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
              · rcases e34 G with r3_10|b3_10
                · rcases e32 G with r3_8|b3_8
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 87962914359585 0 1 4 5 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 131942274404865 0 2 7 6 4 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 52778542401825 0 1 11 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 57691705311265 0 1 11 10 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 92361533633025 0 2 3 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 8820410958625 0 1 2 3 8 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 6049303773985 0 1 2 3 10 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 76456696348705 0 1 5 11 10 6 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
        · exact Or.inr (fast10 92949370765345 0 1 5 10 11 6 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))

theorem b910_69 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (r9_11 : G.red 9 11) (b1_10 : G.blue 1 10) (b4_8 : G.blue 4 8) (b7_9 : G.blue 7 9) (r0_11 : G.red 0 11) (r2_6 : G.red 2 6) (b0_3 : G.blue 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · rcases e25 G with r2_9|b2_9
    · rcases e44 G with r5_8|b5_8
      · exact Or.inl (fast9 167349228798465 0 2 9 8 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e20 G with r2_4|b2_4
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 167127495693345 0 1 4 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e55 G with r7_11|b7_11
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 158880595587585 0 2 3 7 6 4 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_0 G r0_11))
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 94559201145345 0 2 3 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                · rcases e14 G with r1_6|b1_6
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 158909545604385 0 1 6 4 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 123735373796385 0 1 6 2 3 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 158331876767265 0 1 6 5 4 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 158910619080225 0 1 6 7 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 517095008545 0 1 4 5 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 150995608993825 0 1 4 8 9 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 130331906822400 2 4 6 7 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                      · exact Or.inr (fast10 10266104799265 0 1 6 7 9 8 4 5 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_0 G b0_3))
                    · exact Or.inr (fast10 379087989025 0 1 6 7 9 5 4 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
            · rcases e34 G with r3_10|b3_10
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 167127465357825 0 2 5 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                · exact Or.inr (fast10 113538811078945 0 1 8 9 7 11 10 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 151068768182305 0 1 4 5 8 9 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
        · rcases e14 G with r1_6|b1_6
          · rcases e54 G with r7_10|b7_10
            · rcases e30 G with r3_6|b3_6
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 158880595587585 0 2 3 7 6 4 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_0 G r0_11))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 158846194570785 0 1 6 7 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 74101078665505 0 1 10 11 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 3807644065825 0 1 10 5 4 8 9 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
            · exact Or.inr (fast10 6886182660385 0 1 8 9 7 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 370499168545 0 1 6 7 9 8 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
    · rcases e47 G with r5_11|b5_11
      · rcases e48 G with r6_8|b6_8
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 52778542401825 0 1 11 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 57754430908705 0 1 11 10 5 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 573213813025 0 1 5 4 8 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 74247105325345 0 1 10 11 5 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
  · rcases e24 G with r2_8|b2_8
    · rcases e29 G with r3_5|b3_5
      · rcases e34 G with r3_10|b3_10
        · exact Or.inl (fast9 130330820563200 2 6 4 5 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
        · exact Or.inr (fast10 10331413061665 0 1 5 4 8 9 7 6 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_0 G b0_3))
      · exact Or.inr (fast10 3742335803425 0 1 10 6 7 9 8 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
    · exact Or.inr (fast10 4915140274465 0 1 5 10 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))

theorem b910_70 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (r9_11 : G.red 9 11) (b1_10 : G.blue 1 10) (b4_8 : G.blue 4 8) (b7_9 : G.blue 7 9) (r0_11 : G.red 0 11) (b2_6 : G.blue 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · rcases e29 G with r3_5|b3_5
    · rcases e34 G with r3_10|b3_10
      · rcases e27 G with r2_11|b2_11
        · rcases e15 G with r1_7|b1_7
          · exact Or.inl (fast9 158330553464865 0 1 7 6 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
          · rcases e11 G with r1_3|b1_3
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 158909600182305 0 1 3 5 4 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 158910374027520 2 3 7 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_2 G r2_11))
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 140739472603425 0 1 3 5 4 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e25 G with r2_9|b2_9
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 654819274785 0 1 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 130360851781665 0 1 4 5 3 10 11 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_0 G r0_9))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 130360851904545 0 1 3 5 4 10 11 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_0 G r0_9))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 88373405955105 0 1 3 2 11 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 113595593536545 0 1 3 2 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 296511628065 0 1 2 9 8 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                        · exact Or.inr (fast10 95220557873680 1 2 6 7 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
                                    · exact Or.inr (fast10 435809397025 0 1 4 5 8 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 111641136136225 0 1 4 5 10 11 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                            · exact Or.inr (fast10 169344238769680 1 4 5 8 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 169687835149840 1 5 4 8 9 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 158330839775265 0 1 3 7 6 4 5 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 74394579765025 0 1 10 11 7 6 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_5 b5_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 11438917165840 1 3 2 6 7 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_1 G b1_10))
        · exact Or.inr (fast10 169687298279440 1 5 4 8 9 7 6 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_1 G b1_10))
      · exact Or.inr (fast10 11357623916560 1 5 4 8 9 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_1 G b1_10))
    · rcases e40 G with r4_10|b4_10
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 149053703074305 0 2 3 7 6 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
        · exact Or.inr (fast10 702635337505 0 1 8 4 5 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_0 G b0_9))
      · exact Or.inr (fast10 11211031279120 1 8 9 7 6 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_1 G b1_10))
  · exact Or.inr (fast10 74330971067920 1 5 10 11 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))

theorem b910_71 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (r9_11 : G.red 9 11) (b1_10 : G.blue 1 10) (b4_8 : G.blue 4 8) (b7_9 : G.blue 7 9) (b0_11 : G.blue 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · rcases e14 G with r1_6|b1_6
    · rcases e35 G with r3_11|b3_11
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 106069636438305 0 1 6 7 3 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
        · rcases e28 G with r3_4|b3_4
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 130330866758145 0 2 3 4 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
            · rcases e20 G with r2_4|b2_4
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 92359034956065 0 1 6 10 11 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 111051799034145 0 1 6 7 10 11 3 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_2 G r2_4) (r2_0 G r0_2))
                  · exact Or.inr (fast10 186326421882145 0 1 5 3 2 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e54 G with r7_10|b7_10
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 111532834851105 0 1 6 7 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 186105236772385 0 1 8 9 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186326422127905 0 1 5 4 2 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e7 G with r0_9|b0_9
            · rcases e55 G with r7_11|b7_11
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 92979112998945 0 1 6 10 11 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 186105236776225 0 1 8 9 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 176504100378145 0 1 5 4 3 2 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 185967796704385 0 9 8 2 3 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e25 G with r2_9|b2_9
        · rcases e21 G with r2_5|b2_5
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 130331940237825 0 2 3 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 149053990191360 2 5 4 3 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
              · rcases e22 G with r2_6|b2_6
                · rcases e54 G with r7_10|b7_10
                  · rcases e30 G with r3_6|b3_6
                    · rcases e23 G with r2_7|b2_7
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 92801417087265 0 1 6 10 11 9 8 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_0 G r0_2))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 132356178461985 0 1 6 3 2 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                          · exact Or.inr (fast10 74322806198305 0 1 10 11 3 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                      · exact Or.inr (fast10 176357534636065 0 1 5 4 8 9 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 176357668851745 0 1 5 4 8 9 7 6 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 113913273536545 0 1 5 4 3 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 663693317665 0 1 5 4 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 92773759878945 0 1 6 10 11 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 92801408731425 0 1 6 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e40 G with r4_10|b4_10
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 130292182747425 0 1 6 5 4 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                  · exact Or.inr (fast10 176211073472545 0 1 8 9 7 6 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 111706197225505 0 1 5 4 10 11 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
        · exact Or.inr (fast10 179727206029345 0 1 10 5 4 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_0 G b0_11))
    · exact Or.inr (fast10 186187965202465 0 1 6 7 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 186253273464865 0 1 5 4 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_72 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (r1_9 : G.red 1 9) (b7_8 : G.blue 7 8) (r0_3 : G.red 0 3) (_b5_8 : G.blue 5 8) (b4_8 : G.blue 4 8) (r6_10 : G.red 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e57 G with r8_11|b8_11
  · exact Or.inl (fast9 94781455767585 0 1 9 8 11 10 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
  · rcases e56 G with r8_10|b8_10
    · exact Or.inl (fast9 5722876184865 0 1 9 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
    · rcases e47 G with r5_11|b5_11
      · exact Or.inl (fast9 129743538696705 0 2 3 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
      · rcases e20 G with r2_4|b2_4
        · rcases e45 G with r5_9|b5_9
          · exact Or.inl (fast9 208427914785 0 1 9 5 4 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
          · rcases e27 G with r2_11|b2_11
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 225033418785 0 1 9 8 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
              · rcases e5 G with r0_7|b0_7
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 4605900060705 0 1 9 10 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57176836634145 0 1 11 10 6 2 3 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_0 G r0_4))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 57176308150785 0 2 11 10 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 92361175168545 0 1 6 10 11 2 3 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_0 G r0_4))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 94766423381025 0 1 9 2 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                              · exact Or.inr (fast10 186179089626640 1 6 7 8 9 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 186398730630160 1 5 3 2 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 129743530309665 0 1 3 7 6 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 225352181025 0 1 9 8 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 111051556792065 0 3 7 6 10 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 73669292942625 0 1 10 11 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                              · exact Or.inr (fast10 74038922248225 0 1 10 11 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 436383265825 0 1 3 2 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 94560265147425 0 1 4 2 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                  · exact Or.inr (fast10 113630494523425 0 1 4 5 9 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
            · rcases e30 G with r3_6|b3_6
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 225066965025 0 1 9 8 3 7 6 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_0 G r0_4))
                · rcases e4 G with r0_6|b0_6
                  · rcases e49 G with r6_9|b6_9
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 208113591585 0 1 9 6 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 150839319025185 0 1 9 6 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 225352181025 0 1 9 8 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e11 G with r1_3|b1_3
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 113250855827745 0 1 3 7 6 11 10 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_0 G r0_2))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 150633217078305 0 1 3 2 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 150634016163105 0 1 7 3 2 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 129785913514000 1 7 6 5 4 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_1 G b1_8))
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e14 G with r1_6|b1_6
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 208647128865 0 1 9 6 5 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_0 G r0_7))
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 75867963881505 0 1 6 11 10 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
                                        · exact Or.inr (fast10 113612783887120 1 3 2 8 9 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_1 G b1_5))
                                    · exact Or.inr (fast10 105916486066960 1 3 2 8 9 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_1 G b1_6))
                                  · exact Or.inr (fast10 123581788337185 0 1 3 2 8 9 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 207577704225 0 1 9 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 10103172917025 0 1 9 6 7 3 2 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 r4_10 (r10_0 G r0_10))
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 4605900060705 0 1 9 10 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
                                      · exact Or.inr (fast10 181709487612160 2 3 8 9 10 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_2 G b2_11))
                                  · exact Or.inr (fast10 140760702333985 0 1 3 2 8 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 225033418785 0 1 9 8 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
                          · exact Or.inr (fast10 169351721285665 0 1 5 7 6 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e40 G with r4_10|b4_10
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 57177155139105 0 1 11 10 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 75867259045665 0 1 7 11 10 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_6 (r6_0 G r0_6))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 10119060940065 0 1 9 8 2 3 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_4 G r4_6) r4_10 (r10_0 G r0_10))
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 131942268364065 0 1 7 6 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 7697497343265 0 1 7 3 2 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 10103776634145 0 1 9 4 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                                        · exact Or.inr (fast10 92923356577825 0 1 8 10 11 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 169897752789025 0 1 5 4 8 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 74249937118480 1 5 10 11 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                        · exact Or.inr (fast10 186243832357120 2 3 8 7 6 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11))
                      · exact Or.inr (fast10 130316441485345 0 1 5 4 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 92395923338785 0 1 5 10 11 2 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
              · rcases e5 G with r0_7|b0_7
                · rcases e18 G with r1_10|b1_10
                  · rcases e9 G with r0_11|b0_11
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 167126690579745 0 1 7 3 2 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 105916731197200 1 5 4 8 9 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7))
                    · exact Or.inr (fast10 175945066776865 0 1 5 4 8 7 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 169343415711760 1 5 4 8 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 105577429894945 0 1 5 4 8 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e35 G with r3_11|b3_11
          · rcases e33 G with r3_9|b3_9
            · rcases e5 G with r0_7|b0_7
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 208679569185 0 1 9 5 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 208715334945 0 1 9 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 94766171703585 0 1 9 3 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 113473170200865 0 1 9 8 3 11 10 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_0 G r0_2))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 129965794298145 0 1 9 8 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 130306432180480 2 3 8 6 7 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                          · exact Or.inr (fast10 131969751995425 0 1 5 2 3 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 149097191326480 1 5 2 3 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
              · rcases e26 G with r2_10|b2_10
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 132148963076385 0 1 9 6 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                  · exact Or.inr (fast10 130316441485345 0 1 5 4 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 130333470360865 0 1 5 4 2 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
            · rcases e8 G with r0_10|b0_10
              · rcases e49 G with r6_9|b6_9
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 150840660751905 0 1 9 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e42 G with r5_6|b5_6
                      · rcases e5 G with r0_7|b0_7
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 225352181025 0 1 9 8 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 223464740385 0 1 9 8 3 2 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 73667405501985 0 1 10 11 3 2 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 76454813512305 0 2 3 11 10 6 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_1 G r1_6) r1_9 (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 74103656577040 1 5 10 11 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6))
                                · exact Or.inr (fast10 151157082449185 0 1 5 4 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                        · exact Or.inr (fast10 92868470409505 0 1 5 10 11 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 76101074755840 2 3 9 11 10 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
                    · exact Or.inr (fast10 517983200545 0 1 5 4 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 148667417370880 2 3 9 6 7 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
              · exact Or.inr (fast10 169840190186785 0 1 5 4 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e4 G with r0_6|b0_6
            · rcases e5 G with r0_7|b0_7
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 208679569185 0 1 9 5 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                · rcases e8 G with r0_10|b0_10
                  · rcases e15 G with r1_7|b1_7
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 225352181025 0 1 9 8 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 167349223183905 0 1 9 8 3 2 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 9896550941985 0 1 7 3 2 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_6 r6_10 (r10_0 G r0_10))
                              · rcases e54 G with r7_10|b7_10
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 167126695821345 0 1 7 3 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 167333872035105 0 1 9 6 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 132367764824320 2 3 8 7 6 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                                · rcases e48 G with r6_8|b6_8
                                  · rcases e42 G with r5_6|b5_6
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 113250637792545 0 1 7 3 2 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                                      · rcases e14 G with r1_6|b1_6
                                        · rcases e30 G with r3_6|b3_6
                                          · rcases e41 G with r4_11|b4_11
                                            · exact Or.inl (fast9 150633999451425 0 1 7 3 2 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e49 G with r6_9|b6_9
                                              · rcases e29 G with r3_5|b3_5
                                                · exact Or.inl (fast9 653763428385 0 1 7 3 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                                · rcases e26 G with r2_10|b2_10
                                                  · exact Or.inl (fast9 6598001509665 0 1 7 3 2 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                                  · rcases e6 G with r0_8|b0_8
                                                    · rcases e51 G with r6_11|b6_11
                                                      · rcases e25 G with r2_9|b2_9
                                                        · exact Or.inl (fast9 413248603425 0 1 7 3 2 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                                        · rcases e43 G with r5_7|b5_7
                                                          · exact Or.inl (fast9 208113591585 0 1 9 6 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                                          · rcases e11 G with r1_3|b1_3
                                                            · exact Or.inl (fast9 369493619265 0 2 3 1 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                                            · exact Or.inr (fast10 149097110840080 1 3 2 4 5 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                                                      · exact Or.inr (fast10 134576763838720 2 3 5 4 8 9 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_2 G b2_10))
                                                    · exact Or.inr (fast10 131986764358945 0 1 5 4 2 3 11 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_0 G b0_8))
                                              · exact Or.inr (fast10 95221440332560 1 5 2 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
                                          · exact Or.inr (fast10 149097191326480 1 5 2 3 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                                        · exact Or.inr (fast10 132377772835600 1 5 2 3 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                                    · exact Or.inr (fast10 94847786164480 2 3 8 9 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                                  · exact Or.inr (fast10 113294948127760 1 5 4 2 3 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_1 G b1_8))
                            · exact Or.inr (fast10 167843030394145 0 1 5 4 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e33 G with r3_9|b3_9
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 150633999451425 0 1 7 3 2 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 9896550941985 0 1 7 3 2 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_6 r6_10 (r10_0 G r0_10))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 113250637792545 0 1 7 3 2 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                                    · rcases e14 G with r1_6|b1_6
                                      · rcases e55 G with r7_11|b7_11
                                        · exact Or.inl (fast9 148848852882465 0 1 6 2 3 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 276614951505 0 2 3 9 1 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_1 G r1_9) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                          · exact Or.inr (fast10 175935909763105 0 1 8 7 6 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_0 G b0_11))
                                      · exact Or.inr (fast10 185840072853025 0 1 6 7 8 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 176576678351905 0 1 5 2 3 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 186332864603425 0 1 5 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 181707188181025 0 1 8 9 10 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_0 G b0_11))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e30 G with r3_6|b3_6
                        · rcases e3 G with r0_5|b0_5
                          · rcases e51 G with r6_11|b6_11
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 92567651780385 0 1 9 10 11 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                              · exact Or.inr (fast10 113840794850320 1 5 4 2 3 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_1 G b1_7))
                            · exact Or.inr (fast10 71030765213200 1 7 6 11 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
                          · exact Or.inr (fast10 105914709932065 0 1 7 8 9 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 167169312048400 1 7 6 3 2 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_1 G b1_8))
                      · exact Or.inr (fast10 106071350006800 1 5 4 2 3 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                  · exact Or.inr (fast10 134728832541985 0 1 5 4 2 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 123736400618785 0 1 5 4 2 3 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
            · exact Or.inr (fast10 123182249174305 0 1 5 4 2 3 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))

theorem b910_73 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (r1_9 : G.red 1 9) (b7_8 : G.blue 7 8) (r0_3 : G.red 0 3) (b5_8 : G.blue 5 8) (b4_8 : G.blue 4 8) (b6_10 : G.blue 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · rcases e5 G with r0_7|b0_7
    · rcases e58 G with r9_10|b9_10
      · exact Or.inl (fast9 92565269997345 0 1 9 10 11 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
      · rcases e57 G with r8_11|b8_11
        · exact Or.inl (fast9 88184403355425 0 1 9 8 11 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
        · rcases e20 G with r2_4|b2_4
          · rcases e56 G with r8_10|b8_10
            · exact Or.inl (fast9 111274013325345 0 1 9 8 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 208427914785 0 1 9 5 4 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 73669829678625 0 1 10 11 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e29 G with r3_5|b3_5
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 223431194145 0 1 9 8 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 207325066785 0 1 9 7 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150633686856705 0 7 6 2 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 169898004447265 0 1 5 4 8 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e26 G with r2_10|b2_10
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 92360990614305 0 1 2 10 11 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 148434942531105 0 1 7 6 4 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                            · exact Or.inr (fast10 9305739047440 1 2 3 5 4 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                          · exact Or.inr (fast10 10475598660385 0 1 2 3 5 4 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_0 G b0_6))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e3 G with r0_5|b0_5
                          · rcases e15 G with r1_7|b1_7
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 225888917025 0 1 9 8 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 113250512950305 0 1 7 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 207896466465 0 1 9 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 167836168495360 2 3 5 4 8 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 207577704225 0 1 9 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 111633332450320 1 5 3 2 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 88169639077665 0 1 9 4 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) r4_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 144544249741345 0 1 10 6 7 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 130306181496865 0 1 8 7 6 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 7115052696865 0 1 5 3 2 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 149096939664400 1 5 3 2 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
          · rcases e33 G with r3_9|b3_9
            · rcases e9 G with r0_11|b0_11
              · rcases e56 G with r8_10|b8_10
                · exact Or.inl (fast9 167569273147905 0 2 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 208679569185 0 1 9 5 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 225352177185 0 1 9 8 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · exact Or.inr (fast10 149096939848720 1 5 4 2 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                    · exact Or.inr (fast10 130306180522240 2 3 8 7 6 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
              · rcases e32 G with r3_8|b3_8
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 225352177185 0 1 9 8 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · exact Or.inr (fast10 186398899701025 0 1 5 4 2 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186397289112865 0 1 5 4 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 76108810297600 2 3 9 11 10 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4))
    · exact Or.inr (fast10 132378025787425 0 1 5 4 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
  · rcases e21 G with r2_5|b2_5
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 208429028385 0 1 9 2 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
      · rcases e5 G with r0_7|b0_7
        · rcases e43 G with r5_7|b5_7
          · rcases e8 G with r0_10|b0_10
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 150634540507905 0 3 2 5 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
              · exact Or.inr (fast10 60101747810560 2 3 11 4 5 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
            · exact Or.inr (fast10 169758585816865 0 1 5 4 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 111712973912080 1 5 7 6 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
        · exact Or.inr (fast10 132378025787425 0 1 5 4 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
    · rcases e5 G with r0_7|b0_7
      · rcases e20 G with r2_4|b2_4
        · rcases e53 G with r7_9|b7_9
          · rcases e8 G with r0_10|b0_10
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 151076884120065 0 2 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 150840416796705 0 1 9 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e11 G with r1_3|b1_3
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 552263365665 0 1 3 2 6 4 5 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_0 G r0_7))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 590390572065 0 1 3 2 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                      · exact Or.inr (fast10 113295200637985 0 1 5 2 3 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_0 G b0_8))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 207359596065 0 1 9 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 75902652854305 0 1 3 11 10 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
            · rcases e14 G with r1_6|b1_6
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 482706281505 0 1 6 2 3 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 582287123745 0 1 6 4 2 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e56 G with r8_10|b8_10
                      · exact Or.inl (fast9 95140287086625 0 1 6 4 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 141179920929825 0 1 6 2 3 9 8 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_0 G r0_4))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 148846437553185 0 1 6 2 3 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                            · rcases e37 G with r4_7|b4_7
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 552226616865 0 1 6 5 4 2 3 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                · exact Or.inr (fast10 169338839533345 0 1 8 7 6 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 11010306426145 0 1 8 3 2 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 11439799555105 0 1 5 2 3 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 99400730017825 0 1 5 4 11 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 169347395913505 0 1 6 7 8 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 95221691990800 1 5 2 3 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))
        · exact Or.inr (fast10 113295199786000 1 5 4 2 3 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_1 G b1_8))
      · exact Or.inr (fast10 132378025787425 0 1 5 4 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))

theorem b910_74 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (r1_9 : G.red 1 9) (b7_8 : G.blue 7 8) (b0_3 : G.blue 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · rcases e32 G with r3_8|b3_8
    · exact Or.inl (fast9 225066965025 0 1 9 8 3 7 6 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_0 G r0_4))
    · rcases e51 G with r6_11|b6_11
      · rcases e56 G with r8_10|b8_10
        · exact Or.inl (fast9 111274130737185 0 1 9 8 10 11 6 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) r2_4 (r4_0 G r0_4))
        · rcases e37 G with r4_7|b4_7
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 88186248268065 0 1 9 8 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 92567114909985 0 1 9 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e42 G with r5_6|b5_6
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 225223018785 0 1 9 8 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 73669292942625 0 1 10 11 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 207895483425 0 1 9 2 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 140960950716705 0 1 9 8 4 5 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
                          · exact Or.inr (fast10 130313606179105 0 1 5 4 8 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 208143681825 0 1 9 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 148803440388385 0 1 5 4 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                · rcases e26 G with r2_10|b2_10
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 111259098350625 0 1 9 2 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 225318373665 0 1 9 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 130313606179105 0 1 5 4 8 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 9304311638305 0 1 5 6 7 8 9 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
          · rcases e26 G with r2_10|b2_10
            · rcases e49 G with r6_9|b6_9
              · rcases e27 G with r2_11|b2_11
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 88186248268065 0 1 9 8 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 9019554400545 0 1 9 8 5 4 6 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_2 G r2_10) (r2_0 G r0_2))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 129948606596385 0 1 9 6 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 92359036073505 0 1 6 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 75867963881505 0 1 6 11 10 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
                              · exact Or.inr (fast10 130332128223265 0 1 5 4 7 10 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                          · exact Or.inr (fast10 148473855189025 0 1 6 7 4 5 10 11 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_0 G b0_3))
                    · exact Or.inr (fast10 148474170744865 0 1 5 4 7 6 10 11 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_0 G b0_3))
                · exact Or.inr (fast10 141245640124705 0 1 5 4 7 8 9 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 b7_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
              · rcases e9 G with r0_11|b0_11
                · rcases e34 G with r3_10|b3_10
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 167127465357825 0 2 5 4 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 289466198305 0 1 8 9 6 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 10412447014945 0 1 5 4 7 6 9 8 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_0 G b0_3))
                · exact Or.inr (fast10 186334307418145 0 1 5 4 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 225033418785 0 1 9 8 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
              · exact Or.inr (fast10 8827604085025 0 1 5 4 7 6 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 225352181025 0 1 9 8 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
        · exact Or.inr (fast10 92395319372065 0 1 5 10 11 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
  · exact Or.inr (fast10 94845770705185 0 1 8 9 11 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))

theorem b910_75 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (b1_9 : G.blue 1 9) (r0_3 : G.red 0 3) (r5_11 : G.red 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · exact Or.inl (fast9 73667402176545 0 1 10 11 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
  · rcases e26 G with r2_10|b2_10
    · exact Or.inl (fast9 73669549658625 0 2 10 11 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
    · rcases e37 G with r4_7|b4_7
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 52778542401825 0 1 11 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 150634258379265 0 2 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e32 G with r3_8|b3_8
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 130103158321665 0 2 3 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
              · rcases e56 G with r8_10|b8_10
                · exact Or.inl (fast9 92374166872320 2 3 8 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6))
                · rcases e5 G with r0_7|b0_7
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 363334152705 0 2 3 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 92361533633025 0 2 3 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 87980666991105 0 2 3 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e20 G with r2_4|b2_4
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 509004567585 0 1 6 2 3 8 9 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_0 G r0_4))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 370500268545 0 2 6 7 9 8 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e23 G with r2_7|b2_7
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 123507699167745 0 2 3 8 9 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 76528574559760 1 6 7 11 10 2 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_1 G b1_8))
                                  · exact Or.inr (fast10 11584658236705 0 1 6 7 2 3 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 64132458453025 0 1 11 8 9 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_0 G b0_10))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e14 G with r1_6|b1_6
                              · rcases e20 G with r2_4|b2_4
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 131943868204065 0 1 6 2 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 92359033853985 0 1 6 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 509272937505 0 1 6 2 3 8 9 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_7 (r7_0 G r0_7))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 105555590399265 0 1 6 3 2 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_0 G r0_7))
                                        · exact Or.inr (fast10 134509789222945 0 1 5 4 9 8 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 64132458453025 0 1 11 8 9 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_0 G b0_10))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e20 G with r2_4|b2_4
                                  · rcases e21 G with r2_5|b2_5
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 113252253315585 0 2 3 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 371920761345 0 2 5 4 9 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e23 G with r2_7|b2_7
                                          · rcases e6 G with r0_8|b0_8
                                            · rcases e54 G with r7_10|b7_10
                                              · exact Or.inl (fast9 131943884993025 0 2 3 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                              · rcases e9 G with r0_11|b0_11
                                                · exact Or.inl (fast9 158339967693825 0 8 3 2 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                                                · exact Or.inr (fast10 182008959926305 0 1 6 7 10 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                            · exact Or.inr (fast10 167514045939745 0 1 5 4 9 7 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 6896008525840 1 5 4 9 8 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6))
                                    · exact Or.inr (fast10 111633080795920 1 5 2 3 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6))
                                  · exact Or.inr (fast10 11339844524065 0 1 6 7 9 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 11339844520225 0 1 6 7 9 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 64134179752225 0 1 11 8 9 7 6 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_0 G b0_10))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e38 G with r4_8|b4_8
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 129743505150465 0 2 6 7 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 516842361345 0 2 5 4 7 6 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 362765955585 0 2 3 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 94848456620065 0 1 8 9 11 10 3 2 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 b5_7 (b7_0 G b0_7))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 129743538696705 0 2 3 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 132378025787425 0 1 5 4 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e30 G with r3_6|b3_6
                        · rcases e43 G with r5_7|b5_7
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 516812255745 0 2 3 6 7 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 92360996893185 0 2 3 10 11 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 35807008545 0 1 4 5 7 6 2 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_3 G r3_8) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 4980705613345 0 1 5 10 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 225327010305 0 2 9 8 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 6050153719585 0 1 4 5 10 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e11 G with r1_3|b1_3
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 298366417185 0 1 3 9 8 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 140738905389345 0 1 3 6 7 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 169738268342305 0 1 5 7 6 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 87963199575585 0 1 4 5 11 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) r2_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 95140655936545 0 1 3 2 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 4834113233680 1 3 2 10 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_1 G b1_4))
                                · exact Or.inr (fast10 11615611466785 0 1 3 2 4 5 7 6 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 (b7_6 G) b6_9 b9_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 8249175987745 0 1 5 4 3 2 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 94848598181665 0 1 8 9 11 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 130316441485345 0 1 5 4 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
            · rcases e49 G with r6_9|b6_9
              · rcases e20 G with r2_4|b2_4
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 123514745594625 0 3 2 6 9 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 r6_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 130086045557505 0 3 2 6 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 r6_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                    · rcases e56 G with r8_10|b8_10
                      · exact Or.inl (fast9 130038784131585 0 2 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 129743538696705 0 2 3 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                        · rcases e38 G with r4_8|b4_8
                          · rcases e5 G with r0_7|b0_7
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 371859071745 0 3 2 6 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 363294066465 0 1 4 8 9 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                                · exact Or.inr (fast10 7324080178960 1 4 5 7 6 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 61871839274785 0 1 11 9 8 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e15 G with r1_7|b1_7
                              · rcases e29 G with r3_5|b3_5
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 507751172385 0 1 7 4 5 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 619420346145 0 1 7 4 5 3 2 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 r6_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 167834440460065 0 1 5 4 8 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                · exact Or.inr (fast10 64068034922785 0 1 11 9 8 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_0 G b0_10))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 92361533633025 0 2 3 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 371858092545 0 2 3 6 9 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_0 G r0_7))
                                        · rcases e27 G with r2_11|b2_11
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 70989238379265 0 3 2 11 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                            · exact Or.inr (fast10 167834440460065 0 1 5 4 8 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 134574213732385 0 1 5 4 8 9 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 5532801398305 0 1 7 6 10 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 6960684697360 1 5 4 8 9 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7))
                                · exact Or.inr (fast10 11018893027105 0 1 5 4 8 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 8820406642465 0 1 5 4 8 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 169904614696225 0 1 5 4 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e5 G with r0_7|b0_7
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 131943884989185 0 3 2 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e27 G with r2_11|b2_11
                      · rcases e38 G with r4_8|b4_8
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 57546522427905 0 2 11 10 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e56 G with r8_10|b8_10
                              · exact Or.inl (fast9 57198637351425 0 2 11 10 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 92361533633025 0 2 3 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 129743538696705 0 2 3 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 653999419905 0 2 3 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 87963199575585 0 1 4 5 11 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) r2_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                      · rcases e23 G with r2_7|b2_7
                                        · rcases e21 G with r2_5|b2_5
                                          · rcases e43 G with r5_7|b5_7
                                            · rcases e33 G with r3_9|b3_9
                                              · exact Or.inl (fast9 298910626305 0 2 3 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                                              · rcases e15 G with r1_7|b1_7
                                                · exact Or.inl (fast9 123146181384225 0 1 7 6 4 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                                · exact Or.inr (fast10 4980705748240 1 4 5 10 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                                            · exact Or.inr (fast10 11511959621665 0 1 4 5 7 6 9 8 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 11575092274465 0 1 4 5 2 3 8 9 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_0 G b0_10))
                                        · exact Or.inr (fast10 6187055802145 0 1 4 5 10 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 87963199575585 0 1 4 5 11 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) r2_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                              · exact Or.inr (fast10 11437586221345 0 1 4 5 6 9 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_0 G b0_10))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e55 G with r7_11|b7_11
                            · rcases e56 G with r8_10|b8_10
                              · exact Or.inl (fast9 113903942173185 0 2 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e29 G with r3_5|b3_5
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 132561485771265 0 2 3 5 4 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 123799752487425 0 2 3 5 4 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 123146972255265 0 1 6 2 3 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 140739995907105 0 1 3 2 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 4914896511760 1 3 2 10 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))
                                · exact Or.inr (fast10 64068034922785 0 1 11 9 8 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 169760850706465 0 1 5 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 167834440460065 0 1 5 4 8 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                      · exact Or.inr (fast10 64281030710305 0 1 11 2 3 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 169904614696225 0 1 5 4 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 4980705617185 0 1 5 10 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
      · rcases e48 G with r6_8|b6_8
        · rcases e32 G with r3_8|b3_8
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 130103158321665 0 2 3 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
            · rcases e56 G with r8_10|b8_10
              · exact Or.inl (fast9 129763923010305 0 3 2 6 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 r6_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
              · rcases e51 G with r6_11|b6_11
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 507972760065 0 2 3 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 129743790354945 0 2 3 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150633184637985 0 1 3 2 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 123146754143265 0 1 3 2 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 123441764708385 0 1 3 9 8 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 11584872412705 0 1 5 4 7 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 123506189218305 0 2 3 8 9 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 5061490385680 1 3 2 10 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
                    · exact Or.inr (fast10 9523102443280 1 5 4 7 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150634258379265 0 2 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 134730275356705 0 1 5 4 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 129743538696705 0 2 3 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
            · exact Or.inr (fast10 7324079195920 1 5 4 7 6 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 150634258379265 0 2 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
          · exact Or.inr (fast10 169906057510945 0 1 5 4 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_76 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (b1_9 : G.blue 1 9) (r0_3 : G.red 0 3) (b5_11 : G.blue 5 11) (r4_7 : G.red 4 7) (r1_10 : G.red 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · exact Or.inl (fast9 73669511050785 0 1 10 11 6 2 3 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_0 G r0_4))
  · rcases e55 G with r7_11|b7_11
    · exact Or.inl (fast9 73668756072225 0 1 10 11 7 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
    · rcases e24 G with r2_8|b2_8
      · rcases e58 G with r9_10|b9_10
        · exact Or.inl (fast9 3597035730465 0 1 10 9 8 2 3 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_0 G r0_4))
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 73690902001185 0 1 10 11 8 2 3 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_0 G r0_4))
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 73669259135265 0 1 10 11 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e33 G with r3_9|b3_9
              · rcases e56 G with r8_10|b8_10
                · exact Or.inl (fast9 3317728634145 0 1 10 8 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e4 G with r0_6|b0_6
                  · rcases e5 G with r0_7|b0_7
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 298909643265 0 2 3 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 290033406465 0 2 8 9 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 73669309654305 0 1 10 11 2 3 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 (r6_0 G r0_6))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 298618271265 0 1 3 9 8 2 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 289500844545 0 2 8 9 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 3330294454305 0 1 10 4 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 88615755461665 0 1 3 2 11 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 97263840474145 0 1 3 2 11 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 123799590679585 0 1 3 2 7 6 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                    · exact Or.inr (fast10 146525651402785 0 1 8 9 10 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 146525399744545 0 1 8 9 10 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · rcases e3 G with r0_5|b0_5
                · rcases e56 G with r8_10|b8_10
                  · exact Or.inl (fast9 3317603788065 0 1 10 8 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 73669168096545 0 1 10 11 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 3299736049185 0 1 10 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 654246635265 0 5 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 97484855836705 0 1 5 4 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 97266416484385 0 1 5 4 11 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 71031865968400 1 5 4 11 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                · rcases e23 G with r2_7|b2_7
                  · rcases e54 G with r7_10|b7_10
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 3299700283425 0 1 10 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e4 G with r0_6|b0_6
                          · rcases e15 G with r1_7|b1_7
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 434755863585 0 1 7 2 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 26733987105 0 1 7 3 2 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 507762984225 0 1 7 3 2 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_0 G r0_6))
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e35 G with r3_11|b3_11
                                      · exact Or.inl (fast9 92359916873505 0 1 7 10 11 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 507746272545 0 1 7 3 2 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 123434770139425 0 1 8 9 6 7 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                                    · exact Or.inr (fast10 141182708503585 0 1 5 2 3 9 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 88468619299105 0 1 7 6 11 8 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_0 G b0_5))
                          · exact Or.inr (fast10 141182456845345 0 1 5 2 3 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 141027241971745 0 1 8 9 3 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 146524548431905 0 1 8 9 10 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 158619460982305 0 1 8 9 3 2 7 6 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_5 G b5_11) (b5_0 G b0_5))
      · rcases e29 G with r3_5|b3_5
        · rcases e4 G with r0_6|b0_6
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 73667436705825 0 1 10 11 4 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 73667437946145 0 1 10 11 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 3299766269985 0 1 10 7 4 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
                · rcases e30 G with r3_6|b3_6
                  · rcases e49 G with r6_9|b6_9
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 74101188237345 0 1 10 11 8 9 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                      · rcases e56 G with r8_10|b8_10
                        · exact Or.inl (fast9 3659421806625 0 1 10 8 9 6 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 3573505685025 0 1 10 9 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 590143107585 0 2 3 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 97420431327265 0 1 5 4 11 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 73669544597025 0 1 10 11 3 2 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                      · exact Or.inr (fast10 60037071642880 2 3 11 4 5 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
                  · exact Or.inr (fast10 71096038815760 1 5 4 11 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 3300553804065 0 1 10 3 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
            · exact Or.inr (fast10 148659991766305 0 1 9 8 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
        · rcases e5 G with r0_7|b0_7
          · rcases e4 G with r0_6|b0_6
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 73669796005665 0 1 10 11 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
              · rcases e15 G with r1_7|b1_7
                · rcases e49 G with r6_9|b6_9
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 74101188237345 0 1 10 11 8 9 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 507751172385 0 1 7 4 5 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e56 G with r8_10|b8_10
                        · exact Or.inl (fast9 3661828753185 0 1 10 8 9 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 73667406485025 0 1 10 11 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 73669168096545 0 1 10 11 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 481952285985 0 1 7 3 2 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 589604017665 0 5 4 7 3 2 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 150882206639905 0 1 9 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 169831600506145 0 1 5 3 2 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e23 G with r2_7|b2_7
                              · rcases e28 G with r3_4|b3_4
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 73669829682465 0 1 10 11 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 361683846945 0 1 7 8 9 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_0 G r0_4))
                                    · exact Or.inr (fast10 123370093975585 0 1 9 8 7 6 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_0 G b0_5))
                                · exact Or.inr (fast10 150856442275105 0 1 9 8 2 3 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                              · exact Or.inr (fast10 88250683267105 0 1 8 9 11 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_0 G b0_5))
                            · exact Or.inr (fast10 140752364065825 0 1 8 2 3 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 3300524573985 0 1 10 3 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 113250654504225 0 1 7 3 2 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 123434770143265 0 1 8 9 6 7 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_0 G b0_5))
                        · exact Or.inr (fast10 132230863716385 0 1 8 9 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 109515093909760 2 3 10 5 4 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
                · exact Or.inr (fast10 71095187503120 1 7 6 11 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
            · exact Or.inr (fast10 141246881350945 0 1 5 3 2 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 141247133009185 0 1 5 3 2 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))

theorem b910_77 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (b1_9 : G.blue 1 9) (r0_3 : G.red 0 3) (b5_11 : G.blue 5 11) (r4_7 : G.red 4 7) (b1_10 : G.blue 1 10) (r1_11 : G.red 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · exact Or.inl (fast9 57176836634145 0 1 11 10 6 2 3 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_0 G r0_4))
  · rcases e28 G with r3_4|b3_4
    · rcases e54 G with r7_10|b7_10
      · exact Or.inl (fast9 57176081655585 0 1 11 10 7 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
      · rcases e40 G with r4_10|b4_10
        · exact Or.inl (fast9 57176618264865 0 1 11 10 4 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
        · rcases e32 G with r3_8|b3_8
          · rcases e56 G with r8_10|b8_10
            · exact Or.inl (fast9 57196214314785 0 1 11 10 8 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 57546119933985 0 1 11 10 9 8 3 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) r3_7 (r7_4 G r4_7) (r4_0 G r0_4))
              · rcases e5 G with r0_7|b0_7
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 363334152705 0 2 3 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 57177155265825 0 1 11 10 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 57177138550305 0 1 11 10 3 2 6 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_4 G r4_6) r4_7 (r7_0 G r0_7))
                      · rcases e3 G with r0_5|b0_5
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 362515280385 0 2 3 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 52793865426465 0 1 11 8 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 653994980865 0 5 4 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 52778514277665 0 1 11 6 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 146962627428385 0 1 5 4 10 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 6187306481185 0 1 5 4 10 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 111633082089505 0 1 5 4 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 53293649006625 0 1 11 4 6 7 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 509004567585 0 1 6 2 3 8 9 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_0 G r0_4))
                              · exact Or.inr (fast10 146742987784225 0 1 6 7 10 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e21 G with r2_5|b2_5
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 52779049047585 0 1 11 6 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                                · exact Or.inr (fast10 132230612058145 0 1 8 9 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 7985797564705 0 1 8 9 7 6 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_0 G b0_5))
                            · exact Or.inr (fast10 10184820815905 0 1 8 9 7 6 3 2 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_0 G b0_5))
                · exact Or.inr (fast10 97047628152865 0 1 8 9 11 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
          · rcases e21 G with r2_5|b2_5
            · rcases e23 G with r2_7|b2_7
              · rcases e4 G with r0_6|b0_6
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 57174763525665 0 1 11 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 57176903607585 0 1 11 10 2 3 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e56 G with r8_10|b8_10
                        · exact Or.inl (fast9 57610275428385 0 1 11 10 8 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 57519813265185 0 1 11 10 9 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_0 G r0_4))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 53138946623265 0 1 11 8 9 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_0 G r0_4))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 590394761985 0 3 2 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 52778862277665 0 1 11 2 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 146896474892065 0 1 5 4 10 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 52777975322145 0 1 11 6 7 2 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                        · exact Or.inr (fast10 134429633224960 2 3 8 9 7 6 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_2 G b2_10))
                · exact Or.inr (fast10 97047376494625 0 1 8 9 11 5 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 5125592811280 1 5 4 10 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
            · rcases e4 G with r0_6|b0_6
              · rcases e5 G with r0_7|b0_7
                · rcases e15 G with r1_7|b1_7
                  · rcases e7 G with r0_9|b0_9
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 654000402945 0 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e56 G with r8_10|b8_10
                        · exact Or.inl (fast9 113903606444625 0 2 3 7 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 57177155265825 0 1 11 10 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 57174732068385 0 1 11 10 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 653758060065 0 1 7 4 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 52777759299105 0 1 11 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 111778539258640 1 5 2 3 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 361683846945 0 1 7 8 9 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_0 G r0_4))
                                · exact Or.inr (fast10 3742084663585 0 1 10 7 6 9 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_0 G b0_5))
                              · rcases e30 G with r3_6|b3_6
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 53397013677345 0 1 11 3 2 6 7 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) r4_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 129756425128225 0 1 8 7 6 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                                  · exact Or.inr (fast10 130305023886625 0 1 8 3 2 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 8810146653985 0 1 8 7 6 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 167825853859105 0 1 8 3 2 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                  · exact Or.inr (fast10 132378024493840 1 5 2 3 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                · exact Or.inr (fast10 151142586668065 0 1 5 2 3 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
              · exact Or.inr (fast10 151140070085665 0 1 5 2 3 8 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
    · rcases e24 G with r2_8|b2_8
      · rcases e23 G with r2_7|b2_7
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 57544106641185 0 1 11 10 9 8 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
          · rcases e56 G with r8_10|b8_10
            · exact Or.inl (fast9 57198227584545 0 1 11 10 8 2 3 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_0 G r0_4))
            · rcases e25 G with r2_9|b2_9
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 52795751884065 0 1 11 8 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 57176618525985 0 1 11 10 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 298090767105 0 3 2 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · exact Or.inr (fast10 7325186475280 1 5 4 3 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 94845773907745 0 1 8 9 11 10 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
              · rcases e3 G with r0_5|b0_5
                · rcases e15 G with r1_7|b1_7
                  · rcases e52 G with r7_8|b7_8
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 507620443425 0 1 7 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 57176584722465 0 1 11 10 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 18112603425 0 1 7 8 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 57176074225185 0 1 11 10 7 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 149097191522320 1 5 4 3 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                            · exact Or.inr (fast10 9279968138785 0 1 5 4 3 2 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 11439798699280 1 5 4 3 2 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_1 G b1_10))
                  · exact Or.inr (fast10 9241312314640 1 5 4 3 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                · exact Or.inr (fast10 92784189605665 0 1 8 10 11 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 167814692554000 1 5 4 3 2 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_1 G b1_9))
      · rcases e54 G with r7_10|b7_10
        · exact Or.inl (fast9 57176081655585 0 1 11 10 7 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
        · rcases e5 G with r0_7|b0_7
          · rcases e49 G with r6_9|b6_9
            · rcases e15 G with r1_7|b1_7
              · rcases e43 G with r5_7|b5_7
                · rcases e56 G with r8_10|b8_10
                  · exact Or.inl (fast9 57608513820705 0 1 11 10 8 9 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e14 G with r1_6|b1_6
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 57176493679905 0 1 11 10 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 434992853505 0 2 3 7 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 7325186475280 1 5 4 3 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 151140069229840 1 5 4 3 2 8 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_1 G b1_6))
                    · exact Or.inr (fast10 76098241660705 0 1 9 11 10 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 11147746366480 1 9 8 2 3 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_1 G b1_10))
              · exact Or.inr (fast10 151142585812240 1 5 4 3 2 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_1 G b1_7))
            · exact Or.inr (fast10 11504474866960 1 5 4 3 2 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_1 G b1_10))
          · exact Or.inr (fast10 8811821028385 0 1 8 2 3 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))

theorem b910_78 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (_b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (b1_9 : G.blue 1 9) (r0_3 : G.red 0 3) (_b5_11 : G.blue 5 11) (r4_7 : G.red 4 7) (_b1_10 : G.blue 1 10) (_b1_11 : G.blue 1 11) (r2_8 : G.red 2 8) (b5_9 : G.blue 5 9) (r6_9 : G.red 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e44 G with r5_8|b5_8
  · exact Or.inl (fast9 443548250625 0 2 3 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
  · rcases e29 G with r3_5|b3_5
    · exact Or.inl (fast9 289466315265 0 2 8 9 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
    · rcases e15 G with r1_7|b1_7
      · exact Or.inl (fast9 507746272545 0 1 7 3 2 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
      · rcases e26 G with r2_10|b2_10
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 74103335719425 0 2 10 11 8 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167496007034625 0 3 7 6 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e23 G with r2_7|b2_7
              · rcases e40 G with r4_10|b4_10
                · rcases e56 G with r8_10|b8_10
                  · exact Or.inl (fast9 9239632884225 0 2 3 7 6 9 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_0 G r0_4))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 132302273848065 0 3 2 8 9 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 131942805234465 0 1 2 6 7 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 363042607905 0 1 2 8 9 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 589870547745 0 1 2 3 7 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 88623235489825 0 1 7 6 11 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 148806276493840 1 2 3 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                    · exact Or.inr (fast10 186333739896865 0 1 7 6 3 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e30 G with r3_6|b3_6
                  · rcases e10 G with r1_2|b1_2
                    · rcases e42 G with r5_6|b5_6
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 444613608225 0 1 2 3 6 9 8 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_0 G r0_4))
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 360903697185 0 1 2 8 9 3 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 186179055542305 0 1 7 8 9 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 444613608225 0 1 2 3 6 9 8 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_0 G r0_4))
                        · exact Or.inr (fast10 186042254098465 0 1 9 8 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e51 G with r6_11|b6_11
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 113839265821185 0 2 3 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 184206858011425 0 1 2 3 5 4 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_0 G b0_11))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 590363308545 0 2 3 6 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 8286116140545 0 4 6 7 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 184206858011425 0 1 2 3 5 4 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 176430970323745 0 1 2 3 5 8 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 149095500366625 0 1 2 3 5 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 149160512077840 1 7 6 3 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 298551178785 0 1 6 9 8 2 3 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_0 G r0_4))
                · exact Or.inr (fast10 176575826912545 0 1 6 7 2 3 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
        · rcases e30 G with r3_6|b3_6
          · rcases e51 G with r6_11|b6_11
            · rcases e42 G with r5_6|b5_6
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 111338563633665 0 2 8 9 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 363301708545 0 3 2 8 9 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) r4_7 (r7_0 G r0_7))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 434991870465 0 2 3 7 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 130333470115105 0 1 5 3 2 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
              · exact Or.inr (fast10 149096086132240 1 7 6 5 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
            · exact Or.inr (fast10 76592747410960 1 7 6 11 10 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_1 G b1_9))
          · exact Or.inr (fast10 94848600278800 1 5 8 9 11 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7))

theorem b910_79 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (_b1_9 : G.blue 1 9) (r0_3 : G.red 0 3) (b5_11 : G.blue 5 11) (r4_7 : G.red 4 7) (b1_10 : G.blue 1 10) (b1_11 : G.blue 1 11) (r2_8 : G.red 2 8) (b5_9 : G.blue 5 9) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e58 G with r9_10|b9_10
    · rcases e9 G with r0_11|b0_11
      · exact Or.inl (fast9 167633647645185 0 2 3 7 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 111340702175745 0 2 8 9 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
        · rcases e55 G with r7_11|b7_11
          · exact Or.inl (fast9 95074470408705 0 2 3 7 11 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
          · rcases e40 G with r4_10|b4_10
            · rcases e32 G with r3_8|b3_8
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 9303705077025 0 1 7 3 2 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_0 G r0_4))
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 9302950106145 0 1 6 2 3 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_0 G r0_4))
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 8285836427520 2 6 7 3 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e10 G with r1_2|b1_2
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 298366624545 0 1 2 9 8 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · exact Or.inr (fast10 186161943311905 0 1 7 6 9 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 111714116842000 1 2 3 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
                      · exact Or.inr (fast10 176211927000865 0 1 8 9 5 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_0 G b0_11))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 6960145965825 0 3 2 8 9 10 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_4 G r4_10) r4_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e20 G with r2_4|b2_4
                  · rcases e23 G with r2_7|b2_7
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 167633446314240 2 3 7 6 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
                      · exact Or.inr (fast10 141036427962145 0 1 5 9 8 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 176220514838305 0 1 5 9 8 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 176501835457825 0 1 5 4 2 3 8 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_0 G b0_11))
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 7113875727105 0 3 2 6 7 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
              · exact Or.inr (fast10 183908508762145 0 1 8 9 5 4 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
    · rcases e33 G with r3_9|b3_9
      · rcases e23 G with r2_7|b2_7
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 443515687425 0 2 6 7 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 516805976865 0 1 2 6 7 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 580950331905 0 2 6 7 5 4 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
              · rcases e30 G with r3_6|b3_6
                · rcases e34 G with r3_10|b3_10
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 167560398270720 2 6 7 4 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_2 G r2_11))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 298618271265 0 1 3 9 8 2 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                      · exact Or.inr (fast10 95041596961825 0 1 3 2 11 10 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                  · exact Or.inr (fast10 111534271382305 0 1 2 3 10 11 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                · exact Or.inr (fast10 149096910303760 1 2 3 6 7 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
        · rcases e29 G with r3_5|b3_5
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 290068058625 0 2 8 9 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e28 G with r3_4|b3_4
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 298618271265 0 1 3 9 8 2 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 516805585185 0 1 4 6 7 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · exact Or.inr (fast10 148847554339600 1 3 2 7 6 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_1 G b1_4))
              · exact Or.inr (fast10 290352166945 0 1 8 9 5 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 186033631163920 1 8 9 6 7 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_1 G b1_11))
      · rcases e23 G with r2_7|b2_7
        · rcases e15 G with r1_7|b1_7
          · rcases e30 G with r3_6|b3_6
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 653741478945 0 1 7 2 3 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 297292887585 0 1 7 9 8 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 516269102625 0 1 7 6 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 30942861345 0 1 7 6 5 4 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e27 G with r2_11|b2_11
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 129777537733665 0 1 7 2 3 10 11 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_0 G r0_4))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 131942268360225 0 1 7 6 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                            · exact Or.inr (fast10 76568939855905 0 1 8 11 10 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 26651104545 0 1 7 6 2 8 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                          · exact Or.inr (fast10 74357031331105 0 1 10 11 2 3 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 b5_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e9 G with r0_11|b0_11
                          · rcases e56 G with r8_10|b8_10
                            · exact Or.inl (fast9 167156637910305 0 1 7 3 2 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 167126673871905 0 1 7 2 3 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 158360612132385 0 1 7 6 3 2 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_4 G r4_8) r4_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 93061614272545 0 1 8 10 11 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 6050152736545 0 1 5 4 10 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 186231194421025 0 1 5 6 7 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 3988287538465 0 1 10 3 2 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_0 G b0_9))
            · rcases e20 G with r2_4|b2_4
              · rcases e21 G with r2_5|b2_5
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 653647103265 0 1 7 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 129777537729825 0 1 7 3 2 10 11 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_0 G r0_4))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 507678922785 0 1 7 6 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e55 G with r7_11|b7_11
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 75867115395105 0 1 7 11 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 75867266483745 0 1 7 11 10 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                · exact Or.inr (fast10 111630666207265 0 1 5 4 10 11 8 9 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) b3_6 (b6_0 G b0_6))
                              · exact Or.inr (fast10 76568688197665 0 1 8 11 10 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 93047902734625 0 1 5 10 11 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_0 G b0_9))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 297165821985 0 1 7 9 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 76556050396705 0 1 5 11 10 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 297275922465 0 1 7 9 8 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                  · exact Or.inr (fast10 186033379501840 1 8 9 7 6 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 186032289437200 1 8 9 6 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
          · rcases e20 G with r2_4|b2_4
            · rcases e21 G with r2_5|b2_5
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 653714203905 0 3 7 6 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e26 G with r2_10|b2_10
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167126646466305 0 3 7 6 4 5 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 92387012059905 0 3 2 10 11 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 28039287585 0 1 2 5 4 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e43 G with r5_7|b5_7
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 31194519585 0 1 6 7 5 4 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 371635556865 0 2 5 4 9 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 73668981461505 0 2 10 11 6 7 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 148711789638160 1 2 3 9 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                              · exact Or.inr (fast10 186163050595105 0 1 2 3 9 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 184206858994465 0 1 2 3 4 5 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_0 G b0_11))
                      · rcases e12 G with r1_4|b1_4
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 75868567475745 0 1 4 11 10 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                          · exact Or.inr (fast10 184053114929185 0 1 7 6 8 9 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 185969207083105 0 9 8 6 7 1 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e42 G with r5_6|b5_6
                      · rcases e32 G with r3_8|b3_8
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 362514297345 0 2 3 8 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 36058666785 0 1 4 5 6 7 2 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_3 G r3_8) (r3_0 G r0_3))
                            · exact Or.inr (fast10 76418896786960 1 4 5 11 10 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                        · exact Or.inr (fast10 57757262701840 1 5 11 10 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                      · exact Or.inr (fast10 113937770125345 0 1 7 6 5 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 130294965552400 1 5 4 3 2 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
              · rcases e8 G with r0_10|b0_10
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 150652001264385 0 3 2 8 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_4 G r4_8) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 76528320808720 1 7 6 11 10 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                · exact Or.inr (fast10 169669268891425 0 1 7 6 9 3 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 186092939073040 1 7 6 9 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
        · rcases e28 G with r3_4|b3_4
          · rcases e14 G with r1_6|b1_6
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 35490584865 0 1 6 7 3 5 4 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_0 G r0_2))
              · exact Or.inr (fast10 186033631163920 1 8 9 6 7 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_1 G b1_11))
            · rcases e29 G with r3_5|b3_5
              · rcases e8 G with r0_10|b0_10
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 150634223727105 0 2 6 7 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 74330719409680 1 5 10 11 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
                · exact Or.inr (fast10 169806959502625 0 1 6 7 2 3 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 149096339887120 1 6 7 2 3 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
          · exact Or.inr (fast10 186368951272720 1 5 4 3 2 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_1 G b1_11))
  · rcases e5 G with r0_7|b0_7
    · rcases e55 G with r7_11|b7_11
      · rcases e58 G with r9_10|b9_10
        · exact Or.inl (fast9 111340451070465 0 2 8 9 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
        · rcases e8 G with r0_10|b0_10
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 150647962141185 0 2 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 150922835853825 0 2 8 9 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 150635077251585 0 2 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e23 G with r2_7|b2_7
                  · rcases e10 G with r1_2|b1_2
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 150635056349985 0 1 2 3 6 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 150635077239585 0 1 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e15 G with r1_7|b1_7
                          · rcases e53 G with r7_9|b7_9
                            · rcases e4 G with r0_6|b0_6
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 362515268385 0 1 2 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 151003584399105 0 4 6 7 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 150920950212385 0 1 8 9 6 3 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                              · exact Or.inr (fast10 111338612365345 0 1 8 9 10 11 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 186033379501840 1 8 9 7 6 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_1 G b1_11))
                          · exact Or.inr (fast10 11648545277200 1 7 6 3 2 5 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_1 G b1_10))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 150635045794305 0 2 3 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 150785396593665 0 9 8 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 150664282002945 0 4 6 7 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 151350358197025 0 1 2 3 5 4 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                      · exact Or.inr (fast10 186186908250640 1 2 3 6 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 186033631163920 1 8 9 6 7 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_1 G b1_11))
          · rcases e29 G with r3_5|b3_5
            · rcases e15 G with r1_7|b1_7
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 516206913825 0 1 7 4 5 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                · rcases e27 G with r2_11|b2_11
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 113250637792545 0 1 7 3 2 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 70370195903265 0 1 2 11 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                      · exact Or.inr (fast10 169694166729505 0 1 2 3 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169758585813025 0 1 5 4 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169695039127585 0 1 7 6 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e23 G with r2_7|b2_7
              · rcases e26 G with r2_10|b2_10
                · rcases e15 G with r1_7|b1_7
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 75867242460705 0 1 7 11 10 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e53 G with r7_9|b7_9
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 297316910625 0 1 7 9 8 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 74036822904865 0 1 10 11 9 8 4 5 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 169614004744225 0 1 8 9 7 6 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169612645787425 0 1 8 9 6 3 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169695039127585 0 1 7 6 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 64068034922785 0 1 11 9 8 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 169876277708065 0 1 5 3 2 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e7 G with r0_9|b0_9
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 654281287425 0 3 5 4 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e23 G with r2_7|b2_7
            · rcases e8 G with r0_10|b0_10
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 654000402945 0 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e11 G with r1_3|b1_3
                  · rcases e26 G with r2_10|b2_10
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 150634787976225 0 1 3 2 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 130396280861985 0 1 3 7 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 654246635265 0 5 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 74184129052705 0 1 10 11 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 111714114745360 1 5 3 2 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
                  · exact Or.inr (fast10 169760850714640 1 3 5 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
              · exact Or.inr (fast10 169760850706465 0 1 5 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 186033631163920 1 8 9 6 7 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_1 G b1_11))
        · exact Or.inr (fast10 130444755730465 0 1 8 4 5 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
    · exact Or.inr (fast10 130307853647905 0 1 8 4 5 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))

theorem b910_80 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (b1_9 : G.blue 1 9) (r0_3 : G.red 0 3) (b5_11 : G.blue 5 11) (r4_7 : G.red 4 7) (b1_10 : G.blue 1 10) (_b1_11 : G.blue 1 11) (b2_8 : G.blue 2 8) (r7_10 : G.red 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e43 G with r5_7|b5_7
  · rcases e9 G with r0_11|b0_11
    · exact Or.inl (fast9 167127720207105 0 3 2 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e28 G with r3_4|b3_4
      · rcases e39 G with r4_9|b4_9
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 111631569334785 0 2 3 7 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
          · rcases e56 G with r8_10|b8_10
            · exact Or.inl (fast9 7178300236545 0 3 2 6 7 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 589826564865 0 3 2 6 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e33 G with r3_9|b3_9
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 298372903425 0 2 3 9 8 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 482166081825 0 1 6 7 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · rcases e35 G with r3_11|b3_11
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 298341446145 0 2 3 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 94560013469985 0 1 4 3 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 148435767693825 0 2 5 4 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e23 G with r2_7|b2_7
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 516525822465 0 2 6 7 5 4 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 76486396097025 0 2 3 11 10 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 167843031377185 0 1 4 5 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                · exact Or.inr (fast10 176576427918625 0 1 4 5 2 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 176574817330465 0 1 4 5 2 3 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e52 G with r7_8|b7_8
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 371380668705 0 1 4 3 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 298089787905 0 2 3 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 361717393185 0 1 7 8 9 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
                                · exact Or.inr (fast10 129786199443745 0 1 7 6 5 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_0 G b0_8))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e12 G with r1_4|b1_4
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 581263660065 0 1 4 2 7 6 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 551203084065 0 1 4 5 7 6 2 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_3 G r3_9) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 74185260946960 1 5 10 11 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                              · exact Or.inr (fast10 92395923466000 1 4 5 10 11 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                            · exact Or.inr (fast10 185840072853025 0 1 6 7 8 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 131985478542625 0 1 6 7 2 3 11 10 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_0 G b0_8))
                · rcases e20 G with r2_4|b2_4
                  · rcases e12 G with r1_4|b1_4
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 129743852865825 0 1 4 5 7 10 11 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e53 G with r7_9|b7_9
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 435675174945 0 1 4 5 8 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 443862419745 0 1 4 5 7 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 517090808865 0 1 4 2 6 7 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 129743718684705 0 1 4 5 7 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 362505541665 0 1 4 8 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 186049402193185 0 1 9 3 2 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 74192959605025 0 1 10 11 6 7 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) b2_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 71031866820385 0 1 5 11 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 111574664841505 0 1 4 5 10 11 9 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) b2_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 186332864603425 0 1 5 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e34 G with r3_10|b3_10
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 6599008146465 0 1 6 2 3 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
            · rcases e52 G with r7_8|b7_8
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 92386634576385 0 2 3 10 11 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                · rcases e35 G with r3_11|b3_11
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 4769301737985 0 2 3 10 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 111051807486465 0 2 6 7 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                      · exact Or.inr (fast10 186380112581665 0 1 8 2 3 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 179662781519905 0 1 10 5 4 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 186252389711905 0 1 6 7 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186186835724065 0 1 5 4 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186040812266785 0 1 9 8 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e30 G with r3_6|b3_6
    · rcases e35 G with r3_11|b3_11
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 113251896087585 0 1 6 2 3 11 10 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_0 G r0_4))
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 111051807486465 0 2 6 7 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
          · exact Or.inr (fast10 169905454339600 1 6 7 5 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
      · rcases e14 G with r1_6|b1_6
        · rcases e49 G with r6_9|b6_9
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 298557345825 0 1 6 9 8 5 4 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_0 G r0_3))
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 148435731305505 0 1 6 2 3 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
              · rcases e4 G with r0_6|b0_6
                · rcases e7 G with r0_9|b0_9
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 130396599631905 0 1 6 3 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 620145103905 0 1 6 2 3 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 113251896083745 0 1 6 3 2 11 10 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_0 G r0_4))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 654032843265 0 2 3 7 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e15 G with r1_7|b1_7
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 619421582625 0 1 7 3 2 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_6 r6_9 (r9_0 G r0_9))
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e29 G with r3_5|b3_5
                                      · exact Or.inl (fast9 620679877665 0 1 6 2 3 5 4 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_7 r7_9 (r9_0 G r0_9))
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 654496453665 0 1 6 2 3 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_4 G r4_7) r4_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 435747828225 0 2 3 6 8 9 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 362438817825 0 1 6 8 9 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
                                            · exact Or.inr (fast10 150856442148385 0 1 9 8 4 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 169695284070160 1 5 6 7 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                                · exact Or.inr (fast10 106279557494800 1 7 6 5 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                              · exact Or.inr (fast10 105568845386785 0 1 8 2 3 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 620178653985 0 1 2 3 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 654530003745 0 1 2 3 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 75868040332065 0 1 2 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e28 G with r3_4|b3_4
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 654815085345 0 1 2 3 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 9897871885665 0 5 4 3 2 1 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_1 G r1_2) r1_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                                        · exact Or.inr (fast10 169351721289505 0 1 5 7 6 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169334510352400 1 8 6 7 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                                · exact Or.inr (fast10 73699904476705 0 1 10 11 3 2 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                            · exact Or.inr (fast10 87998128744225 0 1 5 4 11 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 71096613548560 1 2 3 11 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (fast10 109577505175585 0 1 10 5 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 105568593728545 0 1 8 2 3 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 169695032411920 1 5 7 6 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
        · exact Or.inr (fast10 111777366964240 1 6 7 5 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
    · exact Or.inr (fast10 169905485796880 1 5 7 6 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))

theorem b910_81 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (b1_9 : G.blue 1 9) (r0_3 : G.red 0 3) (b5_11 : G.blue 5 11) (r4_7 : G.red 4 7) (b1_10 : G.blue 1 10) (b1_11 : G.blue 1 11) (b2_8 : G.blue 2 8) (b7_10 : G.blue 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e30 G with r3_6|b3_6
  · rcases e49 G with r6_9|b6_9
    · rcases e29 G with r3_5|b3_5
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 436061417985 0 2 3 5 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 590143107585 0 2 3 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e14 G with r1_6|b1_6
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 296410843425 0 1 6 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · rcases e34 G with r3_10|b3_10
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 113546100771105 0 1 6 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 129744570504225 0 1 6 2 3 10 11 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_0 G r0_4))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 94558059328545 0 1 6 2 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e33 G with r3_9|b3_9
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 363251392545 0 1 6 8 9 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 360835475745 0 1 6 8 9 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 151142586909985 0 1 5 4 2 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                                · exact Or.inr (fast10 158912182769185 0 1 5 4 3 2 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_0 G b0_7))
                            · exact Or.inr (fast10 113498814760225 0 1 9 3 2 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_0 G b0_8))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e39 G with r4_9|b4_9
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 581482140705 0 1 6 2 3 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                · rcases e56 G with r8_10|b8_10
                                  · exact Or.inl (fast9 7176941294625 0 1 6 2 3 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 167126898143265 0 1 6 7 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e33 G with r3_9|b3_9
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 113250822097185 0 1 6 7 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 183843483615265 0 1 9 8 6 7 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186049402193185 0 1 9 3 2 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 113638546604065 0 1 5 4 9 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 123190553892385 0 1 5 4 3 2 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 132377774129185 0 1 5 4 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · rcases e25 G with r2_9|b2_9
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 550886660385 0 1 6 7 3 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                    · exact Or.inr (fast10 113636248160545 0 1 5 4 9 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 129991489180705 0 1 9 2 3 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_0 G b0_8))
            · rcases e28 G with r3_4|b3_4
              · rcases e41 G with r4_11|b4_11
                · rcases e56 G with r8_10|b8_10
                  · exact Or.inl (fast9 148803504648705 0 2 3 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 141181028217345 0 2 3 7 6 9 8 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_0 G r0_4))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e39 G with r4_9|b4_9
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 148434942780705 0 1 7 6 2 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 414586321185 0 1 3 5 4 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 131942273421825 0 2 7 6 5 4 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                · exact Or.inr (fast10 113613318660880 1 3 2 8 9 11 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) (b7_1 G b1_7))
                          · exact Or.inr (fast10 111713231306785 0 1 6 7 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e32 G with r3_8|b3_8
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 506944772385 0 1 4 5 3 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
                              · exact Or.inr (fast10 92803945334800 1 4 5 10 11 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) (b6_1 G b1_6))
                            · exact Or.inr (fast10 74039232067600 1 5 10 11 9 8 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6))
                          · exact Or.inr (fast10 149097108735265 0 1 5 4 2 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e23 G with r2_7|b2_7
                        · rcases e39 G with r4_9|b4_9
                          · rcases e43 G with r5_7|b5_7
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 141181028217345 0 2 3 7 6 9 8 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_0 G r0_4))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 148847544840705 0 2 3 7 6 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150634540511745 0 2 3 5 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 276579977505 0 1 4 9 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 99398432561185 0 1 4 5 11 9 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 113293776685345 0 1 6 7 5 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 113636248160545 0 1 5 4 9 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 148478152959265 0 1 6 7 2 3 10 11 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 149095498147105 0 1 5 4 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 146897602281505 0 1 6 7 10 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 5541638670625 0 1 6 7 10 5 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_0 G b0_8))
      · rcases e4 G with r0_6|b0_6
        · rcases e14 G with r1_6|b1_6
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 298557345825 0 1 6 9 8 5 4 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_0 G r0_3))
            · rcases e5 G with r0_7|b0_7
              · rcases e42 G with r5_6|b5_6
                · rcases e23 G with r2_7|b2_7
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 276812961825 0 1 6 9 5 4 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 298282555425 0 1 6 9 8 4 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 151076632277505 0 2 3 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 150634754429985 0 1 6 2 3 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_4 G r4_7) r4_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e7 G with r0_9|b0_9
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 654227830305 0 1 6 4 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 654032843265 0 2 3 7 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 620140787745 0 1 6 5 4 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 186189099316240 1 5 3 2 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                              · exact Or.inr (fast10 74393135183905 0 1 10 11 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 129744838870305 0 1 6 3 2 10 11 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_0 G r0_7))
                            · exact Or.inr (fast10 64068034922785 0 1 11 9 8 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 169548136867105 0 1 9 8 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 362981855265 0 1 6 8 9 5 4 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_0 G r0_3))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 589608333825 0 2 3 7 4 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 149097108489505 0 1 5 3 2 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 169906056213520 1 5 3 2 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 185970060186640 1 9 8 2 3 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 151142586664225 0 1 5 3 2 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
          · exact Or.inr (fast10 132377772831760 1 5 3 2 8 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
        · exact Or.inr (fast10 131956870239265 0 1 8 2 3 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
    · rcases e28 G with r3_4|b3_4
      · rcases e29 G with r3_5|b3_5
        · rcases e38 G with r4_8|b4_8
          · rcases e11 G with r1_3|b1_3
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 654529999905 0 1 3 2 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e35 G with r3_11|b3_11
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 57546270777600 2 3 11 10 9 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) (r6_2 G r2_6))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 581230278945 0 1 3 6 7 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 517091177505 0 1 3 2 6 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e34 G with r3_10|b3_10
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 92360705390625 0 1 3 10 11 7 6 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_0 G r0_4))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150634790941185 0 2 5 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 92360990406945 0 1 3 10 11 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 134429885857825 0 1 8 9 6 7 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_0 G b0_10))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e56 G with r8_10|b8_10
                                    · exact Or.inl (fast9 75894371069985 0 1 3 11 10 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) r4_7 (r7_6 G) (r6_0 G r0_6))
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 92387045486625 0 1 3 10 11 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) r4_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 75868315990305 0 1 3 11 10 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 298366417185 0 1 3 9 8 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 111767937390625 0 1 5 4 10 11 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8) (b2_3 G) b3_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 111777655293985 0 1 6 7 10 11 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 148870448284705 0 1 5 2 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e42 G with r5_6|b5_6
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 515486856225 0 1 3 2 6 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                · rcases e41 G with r4_11|b4_11
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 111053225014305 0 1 3 2 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 150633183654945 0 1 3 2 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 113252248138785 0 1 3 2 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                        · rcases e55 G with r7_11|b7_11
                                          · exact Or.inl (fast9 140739994924065 0 1 3 2 6 5 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                          · exact Or.inr (fast10 130444750246945 0 1 8 2 3 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 95283852900385 0 1 5 4 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 7324331702305 0 1 5 6 7 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 4980705613345 0 1 5 10 3 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 186253524010000 1 5 4 2 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 113952075830305 0 1 8 2 3 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 167488534881040 1 3 2 8 9 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_1 G b1_5))
          · rcases e7 G with r0_9|b0_9
            · rcases e9 G with r0_11|b0_11
              · rcases e11 G with r1_3|b1_3
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 652926661665 0 1 3 2 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 654798369825 0 1 3 2 6 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 167126898143745 0 2 6 7 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e23 G with r2_7|b2_7
                          · rcases e8 G with r0_10|b0_10
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 150634787780385 0 1 3 4 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 179663944556800 2 3 10 7 6 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_2 G b2_11))
                            · exact Or.inr (fast10 169897752789025 0 1 5 4 8 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 11357875574800 1 5 4 8 9 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_1 G b1_10))
                        · exact Or.inr (fast10 8820154988065 0 1 5 4 8 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 167488534881040 1 3 2 8 9 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_1 G b1_5))
              · exact Or.inr (fast10 186253525123105 0 1 5 4 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 113952081313825 0 1 8 4 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 186253523825680 1 5 3 2 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
      · exact Or.inr (fast10 11504474866960 1 5 4 3 2 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_1 G b1_10))
  · exact Or.inr (fast10 57901899085840 1 5 11 10 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))

theorem b910_82 (r0_2 : G.red 0 2) (r4_6 : G.red 4 6) (b1_5 : G.blue 1 5) (r3_7 : G.red 3 7) (b1_8 : G.blue 1 8) (b5_10 : G.blue 5 10) (b9_11 : G.blue 9 11) (r0_4 : G.red 0 4) (r2_6 : G.red 2 6) (b1_9 : G.blue 1 9) (r0_3 : G.red 0 3) (b5_11 : G.blue 5 11) (b4_7 : G.blue 4 7) (r2_8 : G.red 2 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e45 G with r5_9|b5_9
  · exact Or.inl (fast9 290033406465 0 2 8 9 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
  · rcases e8 G with r0_10|b0_10
    · rcases e57 G with r8_11|b8_11
      · exact Or.inl (fast9 150664282002945 0 4 6 7 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e50 G with r6_10|b6_10
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 10476549461505 0 4 6 7 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
          · rcases e4 G with r0_6|b0_6
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 9914801087745 0 4 5 8 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_0 G r0_10))
              · rcases e10 G with r1_2|b1_2
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 363042607905 0 1 2 8 9 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 9897087812385 0 1 2 3 7 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_0 G r0_10))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 167125890515745 0 1 2 3 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 167488272728865 0 1 2 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 362791133985 0 1 2 8 9 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 167126646466305 0 3 7 6 4 5 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 73669292942625 0 1 10 11 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 111704381859585 0 3 7 6 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 167496007034625 0 3 7 6 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_0 G r0_11))
                                        · exact Or.inr (fast10 76568687214625 0 1 8 11 10 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                              · rcases e30 G with r3_6|b3_6
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 167152694867745 0 1 3 7 6 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 186398731936000 2 3 5 4 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                                  · exact Or.inr (fast10 76529881522960 1 3 2 11 10 5 4 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 b7_9 (b9_8 G) (b8_1 G b1_8))
                                · exact Or.inr (fast10 141464497776400 1 5 4 7 6 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 167486662140705 0 1 2 8 9 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e49 G with r6_9|b6_9
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 167559676572705 0 1 3 2 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 113251174662945 0 1 2 3 7 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 93086445675280 1 3 2 10 11 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                              · exact Or.inr (fast10 169566725873920 2 3 9 6 7 4 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_2 G b2_10))
                          · exact Or.inr (fast10 9458677933840 1 5 4 7 6 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 150634536321825 0 1 2 3 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 10258361647905 0 1 2 8 9 6 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_0 G r0_10))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 370248591105 0 3 7 6 9 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 186105234556705 0 1 8 9 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186381838385185 0 1 8 5 4 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e30 G with r3_6|b3_6
                  · rcases e35 G with r3_11|b3_11
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 150922550342145 0 2 8 9 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 93011862251265 0 4 6 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 76568687214625 0 1 8 11 10 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e51 G with r6_11|b6_11
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 151067539026945 0 7 3 2 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 88470429713185 0 1 2 3 11 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_0 G b0_7))
                        · exact Or.inr (fast10 71096297009680 1 2 3 11 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 71032188056080 1 2 3 11 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8))
                  · exact Or.inr (fast10 9458935018000 1 2 3 6 7 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
            · exact Or.inr (fast10 111341028769825 0 1 8 9 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e7 G with r0_9|b0_9
          · rcases e3 G with r0_5|b0_5
            · exact Or.inl (fast9 654246635265 0 5 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 94848038797345 0 1 8 9 11 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 149161365471265 0 1 5 4 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
    · rcases e51 G with r6_11|b6_11
      · rcases e49 G with r6_9|b6_9
        · rcases e32 G with r3_8|b3_8
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 73703333329185 0 1 10 11 6 7 3 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_2 G r2_8) (r2_0 G r0_2))
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 130103284150785 0 2 3 8 9 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
              · rcases e10 G with r1_2|b1_2
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 31483061025 0 1 2 6 7 3 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 131942838780705 0 1 2 3 7 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 362765943585 0 1 2 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 298366624545 0 1 2 9 8 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 369443304225 0 1 2 6 9 8 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 r6_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) (r4_0 G r0_4))
                              · rcases e55 G with r7_11|b7_11
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 113251174662945 0 1 2 3 7 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 11285184931105 0 1 8 9 2 3 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 169614708335905 0 1 8 9 2 3 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 11615037847585 0 1 5 4 7 6 3 2 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 b9_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 113613062275105 0 1 5 8 9 11 10 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) b4_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e30 G with r3_6|b3_6
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 289466315265 0 2 8 9 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e53 G with r7_9|b7_9
                        · rcases e50 G with r6_10|b6_10
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 53220349089825 0 1 11 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 148794948268545 0 2 3 8 9 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 370567361025 0 2 3 7 9 8 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 169326776173345 0 1 2 3 5 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 129744961553185 0 1 2 3 5 10 11 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 99246114537505 0 1 8 9 11 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 169876431192865 0 1 2 3 5 4 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 b7_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169906057510945 0 1 5 4 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 11615294931745 0 1 2 3 6 7 4 5 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 b9_10 (b10_0 G b0_10))
          · rcases e26 G with r2_10|b2_10
            · rcases e20 G with r2_4|b2_4
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 3734591542305 0 1 10 2 8 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57176618525985 0 1 11 10 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 31197845025 0 1 6 7 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 296412083745 0 1 6 9 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e5 G with r0_7|b0_7
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 298827843105 0 1 6 9 8 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 94560466536225 0 1 6 4 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 113546100774945 0 1 6 9 8 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 370248591105 0 3 7 6 9 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 169548136863265 0 1 9 8 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169905688175905 0 1 5 7 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169905772060705 0 1 5 7 6 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 74039339610145 0 1 10 11 9 8 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 94848354353185 0 1 8 9 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 370248591105 0 3 7 6 9 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) r2_5 (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 176575539869200 1 6 7 4 5 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_1 G b1_11))
                      · exact Or.inr (fast10 149096625405985 0 1 6 7 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 169904614696225 0 1 5 4 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 507746272545 0 1 7 3 2 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
              · exact Or.inr (fast10 11438308755745 0 1 7 4 5 9 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 169614256832545 0 1 8 9 6 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 169614572388385 0 1 8 9 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
end WildCycles.Offset
