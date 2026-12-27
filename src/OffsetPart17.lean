import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_353 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (b1_11 : G.blue 1 11) (r0_7 : G.red 0 7) (r1_3 : G.red 1 3) (r9_10 : G.red 9 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e48 G with r6_8|b6_8
  · exact Or.inl (fast9 76311234097185 0 1 3 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
  · rcases e24 G with r2_8|b2_8
    · exact Or.inl (fast9 148870277379105 0 1 3 2 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
    · rcases e2 G with r0_4|b0_4
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 76308692938785 0 1 3 11 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 113251048829505 0 2 3 1 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
          · rcases e4 G with r0_6|b0_6
            · rcases e31 G with r3_7|b3_7
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 95074470408225 0 1 3 7 11 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 111340735721505 0 1 8 9 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 113839450371105 0 1 3 2 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 113800796255265 0 1 3 2 7 11 10 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_0 G r0_4))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 76280507215905 0 1 3 11 10 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 57837763428385 0 1 11 10 5 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 57838300168225 0 1 11 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 113839450370625 0 2 3 1 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                      · exact Or.inr (fast10 57219824879905 0 1 11 10 5 4 6 7 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_0 G b0_8))
              · rcases e10 G with r1_2|b1_2
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 113839450370625 0 2 3 1 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 73669577692785 0 4 10 11 3 2 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_1 G r1_2) r1_7 (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 57219534391585 0 1 11 10 4 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 185852990206480 1 2 3 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_1 G b1_11))
            · rcases e29 G with r3_5|b3_5
              · rcases e23 G with r2_7|b2_7
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 111340853295105 0 4 8 9 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_0 G r0_7))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 111326366625825 0 1 7 9 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 r9_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 57757014556705 0 1 11 10 5 4 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 57619575212065 0 1 11 10 5 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 57196256261665 0 1 11 10 8 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
      · rcases e43 G with r5_7|b5_7
        · rcases e34 G with r3_10|b3_10
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 4769838477345 0 1 3 10 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 76281043955745 0 1 3 11 10 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_0 G r0_7))
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 76311108268065 0 1 3 11 10 9 8 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) r5_7 (r7_0 G r0_7))
                · rcases e30 G with r3_6|b3_6
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 113839517478945 0 1 3 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 5787871114785 0 1 8 9 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 8797509073185 0 1 3 6 7 5 4 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_0 G r0_2))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e29 G with r3_5|b3_5
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 8248757540385 0 1 4 5 3 2 10 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_0 G r0_7))
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 111053099185185 0 1 3 2 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_0 G r0_7))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 148436490204705 0 1 3 5 4 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                    · rcases e31 G with r3_7|b3_7
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 146679844058145 0 1 3 2 10 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 132303783213345 0 1 3 8 9 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                          · rcases e25 G with r2_9|b2_9
                                            · exact Or.inl (fast9 113800862775585 0 1 3 6 7 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 57698597312545 0 1 11 10 4 5 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_0 G b0_8))
                                      · exact Or.inr (fast10 57219853153825 0 1 11 10 4 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                              · rcases e4 G with r0_6|b0_6
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 95041334817825 0 1 3 2 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 150920861738785 0 1 8 9 5 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                · exact Or.inr (fast10 57213433772065 0 1 11 10 4 5 3 2 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_0 G b0_6))
                            · exact Or.inr (fast10 57700895752225 0 1 11 10 4 5 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_8 (b8_0 G b0_8))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 111327565592865 0 1 3 9 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                          · exact Or.inr (fast10 57698600641825 0 1 11 10 2 3 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 57836139119905 0 1 11 10 2 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e27 G with r2_11|b2_11
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 94560274363425 0 1 3 2 11 10 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                        · exact Or.inr (fast10 57196224804385 0 1 11 10 8 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 53356489495585 0 1 11 2 3 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 57209058387745 0 1 11 10 6 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 57754435343905 0 1 11 10 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 57610702815265 0 1 11 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))

theorem b910_354 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (b1_11 : G.blue 1 11) (r0_7 : G.red 0 7) (r1_3 : G.red 1 3) (b9_10 : G.blue 9 10) (r0_5 : G.red 0 5) (b4_10 : G.blue 4 10) (r7_8 : G.red 7 8) (b4_9 : G.blue 4 9) (r4_8 : G.red 4 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · exact Or.inl (fast9 363195496065 0 5 4 8 9 2 3 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_1 G r1_3) r1_7 (r7_0 G r0_7))
  · rcases e46 G with r5_10|b5_10
    · exact Or.inl (fast9 75903084736545 0 1 3 11 10 5 4 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_7 G r7_8) (r7_0 G r0_7))
    · rcases e4 G with r0_6|b0_6
      · rcases e33 G with r3_9|b3_9
        · exact Or.inl (fast9 70811941097505 0 1 7 11 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
        · rcases e23 G with r2_7|b2_7
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 105916311762945 0 5 4 8 9 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_0 G r0_7))
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 70399624238625 0 1 7 11 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 31769244225 0 2 3 1 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                · rcases e29 G with r3_5|b3_5
                  · rcases e1 G with r0_3|b0_3
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 509360812065 0 1 3 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 225760868385 0 1 9 8 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 443733783585 0 1 3 2 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 32368899105 0 1 3 2 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 186332899140880 1 6 4 5 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                          · exact Or.inr (fast10 186325110637840 1 6 7 3 2 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 7176946231585 0 1 6 4 5 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 186397323646480 1 6 4 5 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
          · rcases e13 G with r1_5|b1_5
            · exact Or.inl (fast9 123168391203105 0 1 5 4 8 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 186368632518160 1 5 4 6 7 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_1 G b1_11))
      · rcases e30 G with r3_6|b3_6
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 27187951905 0 1 3 6 7 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
          · exact Or.inr (fast10 57608573093665 0 1 11 10 8 9 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 57655815411745 0 1 11 10 4 5 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_0 G b0_6))

theorem b910_355 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (b1_11 : G.blue 1 11) (r0_7 : G.red 0 7) (r1_3 : G.red 1 3) (b9_10 : G.blue 9 10) (r0_5 : G.red 0 5) (b4_10 : G.blue 4 10) (r7_8 : G.red 7 8) (b4_9 : G.blue 4 9) (_b4_8 : G.blue 4 8) (r0_6 : G.red 0 6) (r2_9 : G.red 2 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e44 G with r5_8|b5_8
  · exact Or.inl (fast9 70884955018785 0 1 7 11 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
  · rcases e46 G with r5_10|b5_10
    · exact Or.inl (fast9 74185093174785 0 5 10 11 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
    · rcases e50 G with r6_10|b6_10
      · exact Or.inl (fast9 74185124632065 0 6 10 11 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
      · rcases e6 G with r0_8|b0_8
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 74185091077665 0 1 10 11 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 70886558488065 0 5 4 11 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
            · rcases e1 G with r0_3|b0_3
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 76384114325025 0 1 3 11 10 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                · rcases e43 G with r5_7|b5_7
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 581436717345 0 1 3 4 5 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 88550464841505 0 1 6 7 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 151004339254305 0 1 3 2 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e31 G with r3_7|b3_7
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 70958597551905 0 1 3 11 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 11648009393185 0 1 6 2 3 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 11649083133985 0 1 6 7 3 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 11034903930145 0 1 6 7 2 3 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_0 G b0_10))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 88550464841505 0 1 6 7 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 151004339254305 0 1 3 2 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · exact Or.inr (fast10 169832726659105 0 1 6 7 5 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e20 G with r2_4|b2_4
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 70370196993825 0 1 3 11 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_0 G r0_5))
                  · exact Or.inr (fast10 3659453147425 0 1 10 8 9 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 57681416595745 0 1 11 10 5 8 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
        · rcases e20 G with r2_4|b2_4
          · rcases e43 G with r5_7|b5_7
            · rcases e53 G with r7_9|b7_9
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 73669703849505 0 1 10 11 3 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 123516826432545 0 1 3 2 9 8 11 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_0 G r0_5))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 277184132385 0 1 3 9 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_2 G r2_9) r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 75868727096865 0 1 3 11 10 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                      · exact Or.inr (fast10 57698600641825 0 1 11 10 2 3 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_8 (b8_0 G b0_8))
              · exact Or.inr (fast10 57838300168225 0 1 11 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 57838018035745 0 1 11 10 4 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 76447733528865 0 1 3 11 10 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
            · exact Or.inr (fast10 57837481295905 0 1 11 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_356 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (b1_11 : G.blue 1 11) (r0_7 : G.red 0 7) (r1_3 : G.red 1 3) (b9_10 : G.blue 9 10) (r0_5 : G.red 0 5) (b4_10 : G.blue 4 10) (r7_8 : G.red 7 8) (b4_9 : G.blue 4 9) (b4_8 : G.blue 4 8) (r0_6 : G.red 0 6) (b2_9 : G.blue 2 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · rcases e33 G with r3_9|b3_9
    · exact Or.inl (fast9 132239368138785 0 1 3 9 8 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
    · rcases e23 G with r2_7|b2_7
      · rcases e2 G with r0_4|b0_4
        · exact Or.inl (fast9 113251048829985 0 1 3 2 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 131943099282465 0 1 3 2 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
          · exact Or.inr (fast10 57608548022305 0 1 11 10 8 9 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_0 G b0_4))
      · rcases e2 G with r0_4|b0_4
        · exact Or.inl (fast9 113251048829505 0 2 3 1 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
        · exact Or.inr (fast10 57610695477025 0 1 11 10 8 9 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
  · rcases e1 G with r0_3|b0_3
    · rcases e14 G with r1_6|b1_6
      · rcases e41 G with r4_11|b4_11
        · exact Or.inl (fast9 123147006784065 0 2 3 1 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
        · rcases e6 G with r0_8|b0_8
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 123580218116385 0 1 6 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 87962064283425 0 1 6 7 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
              · rcases e7 G with r0_9|b0_9
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 111705388495425 0 2 3 1 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 76521117069345 0 1 3 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e2 G with r0_4|b0_4
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 87992614601505 0 1 2 3 11 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 654818033745 0 4 5 3 1 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_1 G r1_3) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150634170054225 0 4 5 7 1 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_1 G r1_7) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 64360090461985 0 1 11 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 132668405981440 2 3 5 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 654816851025 0 5 3 2 1 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) (r2_1 G r1_2) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 57763021088545 0 1 11 10 5 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                      · rcases e31 G with r3_7|b3_7
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150784574517345 0 9 8 7 6 1 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6) r1_3 r3_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 653994979425 0 5 4 7 6 1 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_6 G) (r6_1 G r1_6) r1_3 r3_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e30 G with r3_6|b3_6
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 88477459832865 0 1 6 7 11 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 11341018907425 0 1 2 3 9 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                                  · exact Or.inr (fast10 11293774250785 0 1 2 9 8 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 11583618433825 0 1 2 3 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 169896029078305 0 1 2 3 8 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 11584692171280 1 2 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_1 G b1_10))
                · rcases e54 G with r7_10|b7_10
                  · rcases e32 G with r3_8|b3_8
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 76456440901665 0 1 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 113475334459425 0 1 9 8 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 18632684145 0 2 3 8 7 6 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6) r1_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 94598667977505 0 1 2 3 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_0 G r0_8))
                              · rcases e31 G with r3_7|b3_7
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 94559889015585 0 1 2 3 11 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 57902473019425 0 1 11 10 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 53504421160225 0 1 11 4 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e29 G with r3_5|b3_5
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 113252000550945 0 1 4 5 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                              · rcases e37 G with r4_7|b4_7
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 225643548705 0 1 9 8 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 131943161475105 0 1 3 5 4 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                    · rcases e30 G with r3_6|b3_6
                                      · exact Or.inl (fast9 94559939346465 0 1 6 3 11 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 9522034131745 0 1 2 3 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 113290550203425 0 1 6 2 3 11 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 9523359515425 0 1 2 6 7 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 9522034131745 0 1 2 3 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 167843032613665 0 1 2 3 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                          · exact Or.inr (fast10 10584251122465 0 1 2 3 7 6 4 5 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_0 G b0_9))
                    · exact Or.inr (fast10 57900459788065 0 1 11 10 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e42 G with r5_6|b5_6
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 36344969505 0 1 3 4 5 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_0 G r0_2))
                        · exact Or.inr (fast10 57863242746145 0 1 11 10 7 6 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 62300485845025 0 1 11 4 5 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 57901897418785 0 1 11 10 7 6 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e34 G with r3_10|b3_10
            · rcases e29 G with r3_5|b3_5
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 92803656855585 0 1 3 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 87962064283425 0 1 6 7 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 129744674967585 0 1 4 5 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 92940558938145 0 1 3 10 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 111051807946785 0 1 6 7 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
                          · rcases e33 G with r3_9|b3_9
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 132239509696545 0 1 3 9 8 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                              · exact Or.inr (fast10 57836121229345 0 1 11 10 6 4 5 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 151157083432225 0 1 4 5 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (fast10 57837472909345 0 1 11 10 7 6 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 57836036257825 0 1 11 10 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 60035058399265 0 1 11 4 5 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
      · rcases e31 G with r3_7|b3_7
        · rcases e29 G with r3_5|b3_5
          · rcases e26 G with r2_10|b2_10
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 129743187363105 0 1 7 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 148436490204705 0 1 3 5 4 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e6 G with r0_8|b0_8
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 111568486413345 0 1 3 2 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 132166075836705 0 1 9 8 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 132239358703905 0 1 3 9 8 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 111052563428385 0 1 3 2 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 186333700318480 1 6 7 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 186332901356560 1 6 3 2 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 111052563428385 0 1 3 2 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 113912255414305 0 1 6 7 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e33 G with r3_9|b3_9
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 123443275640865 0 1 3 9 8 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 361592547105 0 1 7 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e6 G with r0_8|b0_8
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 73669584310305 0 1 10 11 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 131943161475105 0 1 3 5 4 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 298657984545 0 1 3 9 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 151067960766465 0 5 4 7 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 95147486572545 0 5 4 7 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 11501978294305 0 1 6 4 5 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_0 G b0_10))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e30 G with r3_6|b3_6
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 123735327977505 0 1 3 5 4 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                  · rcases e43 G with r5_7|b5_7
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 444533528865 0 1 4 5 3 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_0 G r0_2))
                                      · rcases e32 G with r3_8|b3_8
                                        · rcases e17 G with r1_9|b1_9
                                          · exact Or.inl (fast9 225227331105 0 1 9 8 3 2 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 590143107105 0 1 3 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                            · rcases e34 G with r3_10|b3_10
                                              · exact Or.inl (fast9 95147486572545 0 5 4 7 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_0 G r0_8))
                                              · rcases e21 G with r2_5|b2_5
                                                · exact Or.inl (fast9 297972218145 0 1 3 9 8 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                                · exact Or.inr (fast10 9521998362145 0 1 6 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 7322975110945 0 1 6 4 5 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 9523072206625 0 1 6 7 5 4 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 9522000577825 0 1 6 3 2 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 9523074303265 0 1 6 7 2 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e54 G with r7_10|b7_10
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 94834766917665 0 1 3 9 11 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 435018758145 0 5 4 7 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_0 G r0_6))
                              · exact Or.inr (fast10 149095551665185 0 1 6 2 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 6160116024865 0 1 6 7 10 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_2 G b2_10) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 7258550597665 0 1 6 4 5 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e6 G with r0_8|b0_8
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 444684521505 0 1 4 5 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 92803656855585 0 1 3 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 76382513160225 0 1 7 11 10 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                              · exact Or.inr (fast10 186325115602960 1 6 7 4 5 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 8359137052705 0 1 6 7 4 5 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_2 G b2_10) b2_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 186230626354960 1 6 7 4 5 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
              · rcases e37 G with r4_7|b4_7
                · rcases e6 G with r0_8|b0_8
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 123735327977505 0 1 3 5 4 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 73669168092705 0 1 10 11 3 2 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 131943161475105 0 1 3 5 4 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 224688245025 0 1 9 8 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 590143107105 0 1 3 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 150634977702945 0 1 3 2 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 70371049420065 0 1 3 11 2 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 169737163405345 0 1 6 4 5 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 186332899140880 1 6 4 5 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                              · exact Or.inr (fast10 186186874700560 1 6 2 3 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 186230629684240 1 6 7 2 3 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 7258550601505 0 1 6 4 5 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 186230626351120 1 6 7 4 5 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11))
          · exact Or.inr (fast10 186332899137040 1 6 4 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
        · exact Or.inr (fast10 186230629680400 1 6 7 3 2 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
    · exact Or.inr (fast10 57754430908705 0 1 11 10 5 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))

theorem b910_357 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (b1_11 : G.blue 1 11) (r0_7 : G.red 0 7) (r1_3 : G.red 1 3) (b9_10 : G.blue 9 10) (r0_5 : G.red 0 5) (b4_10 : G.blue 4 10) (b7_8 : G.blue 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · rcases e20 G with r2_4|b2_4
    · rcases e4 G with r0_6|b0_6
      · rcases e46 G with r5_10|b5_10
        · exact Or.inl (fast9 148436492301345 0 1 3 2 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
        · rcases e7 G with r0_9|b0_9
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 70408213059105 0 1 7 11 3 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_0 G r0_8))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 71022384993825 0 1 7 11 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e10 G with r1_2|b1_2
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 88551068812065 0 1 2 3 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 70957960484385 0 1 7 11 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 88615493321505 0 1 2 3 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 70371302061345 0 1 3 11 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 111051556783905 0 1 7 6 10 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e2 G with r0_4|b0_4
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 129744670704465 0 4 2 3 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e13 G with r1_5|b1_5
                                    · exact Or.inl (fast9 123147604223265 0 1 5 4 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 75867117610785 0 1 7 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 70370196993825 0 1 3 11 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 185836090132240 1 5 4 8 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                                · exact Or.inr (fast10 57829425283105 0 1 11 10 5 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 70370196993825 0 1 3 11 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 57204810295585 0 1 11 10 4 5 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 123147606319905 0 1 2 4 5 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 186398983594240 2 3 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                        · exact Or.inr (fast10 186059967504640 2 3 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11))
                · rcases e30 G with r3_6|b3_6
                  · rcases e31 G with r3_7|b3_7
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 589283415585 0 1 7 6 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 70370196993825 0 1 3 11 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 186252389712400 1 2 6 7 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 185852990206480 1 2 3 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 186397359419920 1 2 3 6 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
          · exact Or.inr (fast10 57902724677665 0 1 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 57692591030305 0 1 11 10 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
    · rcases e30 G with r3_6|b3_6
      · rcases e25 G with r2_9|b2_9
        · rcases e38 G with r4_8|b4_8
          · exact Or.inl (fast9 363195496065 0 5 4 8 9 2 3 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_1 G r1_3) r1_7 (r7_0 G r0_7))
          · rcases e4 G with r0_6|b0_6
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 481918735905 0 1 7 6 3 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 516277949985 0 1 7 6 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 88550464841505 0 1 6 7 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 76455518168865 0 1 7 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 185835489494800 1 6 7 8 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
            · exact Or.inr (fast10 57692591030305 0 1 11 10 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
        · rcases e14 G with r1_6|b1_6
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 131943099281985 0 2 3 1 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 123735407342145 0 2 3 1 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
              · rcases e1 G with r0_3|b0_3
                · rcases e29 G with r3_5|b3_5
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 589289705505 0 1 7 6 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e10 G with r1_2|b1_2
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 123147006788385 0 1 2 3 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 88551068812065 0 1 2 3 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e7 G with r0_9|b0_9
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 88000716890145 0 1 6 7 11 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 92360714257185 0 1 2 10 11 7 6 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_5 (r5_0 G r0_5))
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 73668730908705 0 1 10 11 7 6 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) (r4_0 G r0_4))
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 123147005805345 0 1 2 3 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 94559133069345 0 1 6 7 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                                            · exact Or.inr (fast10 74395399102720 2 3 10 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                                      · exact Or.inr (fast10 59891613171745 0 1 11 4 5 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 167827012460800 2 3 8 7 6 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                              · exact Or.inr (fast10 57902724677665 0 1 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 186042255082000 1 2 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 57619290652705 0 1 11 10 5 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                  · exact Or.inr (fast10 167844724875520 2 3 5 4 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                · exact Or.inr (fast10 53074639497505 0 1 11 9 8 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
          · rcases e21 G with r2_5|b2_5
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 113251115350305 0 1 3 6 7 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_0 G r0_2))
              · exact Or.inr (fast10 186179090056720 1 6 7 8 9 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
            · exact Or.inr (fast10 186179089073680 1 6 7 8 9 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
      · rcases e12 G with r1_4|b1_4
        · rcases e47 G with r5_11|b5_11
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 123147607421505 0 2 3 1 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
            · exact Or.inr (fast10 57692591030305 0 1 11 10 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 151068016779520 2 3 6 7 8 9 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4))
        · exact Or.inr (fast10 186398980326160 1 4 2 3 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
  · exact Or.inr (fast10 57563708588065 0 1 11 10 9 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))

theorem b910_358 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (b1_11 : G.blue 1 11) (r0_7 : G.red 0 7) (r1_3 : G.red 1 3) (b9_10 : G.blue 9 10) (b0_5 : G.blue 0 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e52 G with r7_8|b7_8
  · rcases e25 G with r2_9|b2_9
    · rcases e48 G with r6_8|b6_8
      · exact Or.inl (fast9 70950007617825 0 1 3 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
      · rcases e37 G with r4_7|b4_7
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 129743182924065 0 1 7 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e1 G with r0_3|b0_3
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 371790984225 0 1 3 2 9 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_0 G r0_7))
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 76384114325025 0 1 3 11 10 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                · rcases e30 G with r3_6|b3_6
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 581230278945 0 1 3 6 7 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 76447733528865 0 1 3 11 10 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · exact Or.inr (fast10 57828893458465 0 1 11 10 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                  · exact Or.inr (fast10 57827567625505 0 1 11 10 2 3 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
            · rcases e22 G with r2_6|b2_6
              · rcases e20 G with r2_4|b2_4
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 517816530465 0 1 3 5 4 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                  · exact Or.inr (fast10 57544099274785 0 1 11 10 9 8 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                · exact Or.inr (fast10 57608404248865 0 1 11 10 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 57617125779745 0 1 11 10 5 9 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 57546247831585 0 1 11 10 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
    · rcases e22 G with r2_6|b2_6
      · rcases e28 G with r3_4|b3_4
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 75867114408225 0 1 7 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast9 371380730145 0 1 3 4 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
            · rcases e43 G with r5_7|b5_7
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 111052687948065 0 1 3 4 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                · rcases e32 G with r3_8|b3_8
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 105915906799905 0 1 3 8 9 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 73695062153505 0 1 10 11 3 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 225644531745 0 1 9 8 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 581587709985 0 1 3 4 5 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 131943011465505 0 1 3 4 5 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                · rcases e31 G with r3_7|b3_7
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 14904805665 0 1 8 3 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                      · rcases e23 G with r2_7|b2_7
                                        · rcases e47 G with r5_11|b5_11
                                          · exact Or.inl (fast9 105555135052065 0 1 3 4 5 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                          · rcases e30 G with r3_6|b3_6
                                            · rcases e41 G with r4_11|b4_11
                                              · exact Or.inl (fast9 94560013531425 0 1 3 4 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                              · rcases e1 G with r0_3|b0_3
                                                · rcases e44 G with r5_8|b5_8
                                                  · exact Or.inl (fast9 27788589345 0 1 3 4 5 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                                  · rcases e33 G with r3_9|b3_9
                                                    · rcases e38 G with r4_8|b4_8
                                                      · exact Or.inl (fast9 435805239585 0 1 3 4 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                                      · rcases e57 G with r8_11|b8_11
                                                        · exact Or.inl (fast9 94577193138465 0 1 3 8 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                                        · rcases e34 G with r3_10|b3_10
                                                          · rcases e12 G with r1_4|b1_4
                                                            · exact Or.inl (fast9 435805178145 0 1 4 3 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                                            · rcases e13 G with r1_5|b1_5
                                                              · exact Or.inl (fast9 27786500385 0 1 5 4 3 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                                              · rcases e48 G with r6_8|b6_8
                                                                · exact Or.inl (fast9 517163200545 0 1 3 4 5 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                                                · exact Or.inr (fast10 57617131570465 0 1 11 10 2 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                                          · exact Or.inr (fast10 148721843660065 0 1 8 9 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                    · exact Or.inr (fast10 148721843656225 0 1 8 9 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 132229164804385 0 1 8 9 4 5 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 9083950819105 0 1 8 9 6 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 9085561407265 0 1 8 9 6 7 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 57588945847585 0 1 11 10 2 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 9003671840545 0 1 9 6 7 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 59672004984865 0 1 11 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e24 G with r2_8|b2_8
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 517012207905 0 1 3 4 5 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                              · exact Or.inr (fast10 57610420682785 0 1 11 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e30 G with r3_6|b3_6
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 75867116497185 0 1 7 11 10 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 74036823000865 0 1 10 11 9 8 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                                  · exact Or.inr (fast10 3805517792545 0 1 10 3 2 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                                · exact Or.inr (fast10 3741089830945 0 1 10 4 5 9 8 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_0 G b0_6))
                              · exact Or.inr (fast10 3743505713185 0 1 10 4 5 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 3713440974625 0 1 10 4 5 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 57745846396705 0 1 11 10 8 3 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 57610957422625 0 1 11 10 8 9 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
        · exact Or.inr (fast10 57608407451425 0 1 11 10 8 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 57608541636385 0 1 11 10 8 9 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
  · exact Or.inr (fast10 57545996173345 0 1 11 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_359 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (b1_11 : G.blue 1 11) (r0_7 : G.red 0 7) (b1_3 : G.blue 1 3) (r2_6 : G.red 2 6) (r0_4 : G.red 0 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · exact Or.inl (fast9 92361530173185 0 4 5 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
  · rcases e53 G with r7_9|b7_9
    · rcases e44 G with r5_8|b5_8
      · exact Or.inl (fast9 70812476977665 0 2 3 11 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
      · rcases e58 G with r9_10|b9_10
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 111340450482465 0 1 8 9 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
          · rcases e31 G with r3_7|b3_7
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 95074201976865 0 1 7 3 11 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 123146183730465 0 1 7 6 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 111326508644385 0 1 7 9 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 95074201389345 0 1 7 3 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                    · exact Or.inr (fast10 129764023677985 0 1 3 2 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
            · exact Or.inr (fast10 186333740212240 1 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
        · rcases e23 G with r2_7|b2_7
          · rcases e4 G with r0_6|b0_6
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 131942268364065 0 1 7 6 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
              · rcases e52 G with r7_8|b7_8
                · rcases e18 G with r1_10|b1_10
                  · rcases e31 G with r3_7|b3_7
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 123146183730465 0 1 7 6 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 105850425341985 0 1 7 9 8 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 74150613898785 0 1 10 11 3 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 73708198712865 0 1 10 11 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                            · exact Or.inr (fast10 167512321242145 0 1 3 2 9 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                    · exact Or.inr (fast10 186398164721680 1 3 7 6 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 123146183730465 0 1 7 6 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 297167058465 0 1 7 9 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 131959531529505 0 1 7 8 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 150930251085345 0 1 7 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 93012617094945 0 1 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 70949521085985 0 1 7 11 3 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 106207833641985 0 4 5 2 3 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 11583649887265 0 1 3 2 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e20 G with r2_4|b2_4
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 297317893665 0 1 7 9 8 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 111257907197985 0 1 9 7 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 106069384780065 0 1 7 6 3 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                      · rcases e31 G with r3_7|b3_7
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 297259333665 0 1 7 9 8 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_0 G r0_4))
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 113250570688545 0 1 7 6 3 11 10 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_0 G r0_4))
                                            · exact Or.inr (fast10 6223549576225 0 1 3 2 10 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 9523107868705 0 1 3 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 132667318546465 0 1 3 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 132667251438625 0 1 3 2 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 9523926741025 0 1 3 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 76447884521985 0 2 3 11 10 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                          · exact Or.inr (fast10 185836915532560 1 3 2 8 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 186178351866640 1 3 2 8 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                · rcases e21 G with r2_5|b2_5
                  · rcases e7 G with r0_9|b0_9
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 123799009781025 0 1 7 6 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 653714195745 0 1 7 6 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 74288019297825 0 1 10 11 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                            · rcases e24 G with r2_8|b2_8
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150930251085345 0 1 7 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 653713757985 0 1 7 6 3 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 11649935552545 0 1 3 5 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 185836096660240 1 3 2 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 186252388737040 1 3 6 7 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 57902724677665 0 1 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 185853809074960 1 3 2 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_1 G b1_11))
            · rcases e24 G with r2_8|b2_8
              · rcases e26 G with r2_10|b2_10
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 111051488719905 0 1 7 2 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 123146183730465 0 1 7 6 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 132238553409825 0 1 7 9 8 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                      · exact Or.inr (fast10 130103326093345 0 1 3 8 9 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                · exact Or.inr (fast10 6004541043745 0 1 3 2 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 8130549855265 0 1 3 2 8 9 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
          · exact Or.inr (fast10 185852990202640 1 3 2 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_1 G b1_11))
    · rcases e25 G with r2_9|b2_9
      · rcases e6 G with r0_8|b0_8
        · rcases e29 G with r3_5|b3_5
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 131942268364065 0 1 7 6 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 111051555827745 0 1 7 6 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
              · rcases e20 G with r2_4|b2_4
                · rcases e24 G with r2_8|b2_8
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 76309489846305 0 1 7 11 10 9 8 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_4 (r4_0 G r0_4))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 73705940539425 0 1 10 11 3 5 4 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_0 G r0_8))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 39534888225 0 1 7 6 2 4 5 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 186106679599120 1 3 8 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 186178383323920 1 3 2 8 9 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 186231800734480 1 3 2 4 5 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
          · exact Or.inr (fast10 186334559084560 1 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
        · exact Or.inr (fast10 57838300168225 0 1 11 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 186093794698000 1 3 2 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))

theorem b910_360 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (b1_11 : G.blue 1 11) (r0_7 : G.red 0 7) (b1_3 : G.blue 1 3) (r2_6 : G.red 2 6) (b0_4 : G.blue 0 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e24 G with r2_8|b2_8
  · rcases e43 G with r5_7|b5_7
    · rcases e58 G with r9_10|b9_10
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 76281043956225 0 2 3 11 10 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_0 G r0_7))
        · rcases e31 G with r3_7|b3_7
          · exact Or.inl (fast9 95074201389345 0 1 7 3 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
          · exact Or.inr (fast10 186333740212240 1 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
      · rcases e54 G with r7_10|b7_10
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 57764364099840 2 3 11 10 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8))
          · rcases e21 G with r2_5|b2_5
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 131943815669025 0 1 4 5 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 132167149577505 0 1 9 8 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 93012617094945 0 1 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 129743181941025 0 1 7 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 87961811511585 0 1 7 6 11 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 92359941449505 0 1 7 10 11 3 2 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_6 (r6_0 G r0_6))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e53 G with r7_9|b7_9
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 297300003105 0 1 7 9 8 4 5 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                  · rcases e30 G with r3_6|b3_6
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 105554043570465 0 1 7 5 4 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 73669836559905 0 1 10 11 3 2 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e31 G with r3_7|b3_7
                                          · rcases e46 G with r5_10|b5_10
                                            · exact Or.inl (fast9 111051601381665 0 1 7 5 10 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e37 G with r4_7|b4_7
                                              · exact Or.inl (fast9 123146213820705 0 1 7 4 5 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 57619575734305 0 1 11 10 5 9 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 132668402839585 0 1 3 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 57608572014625 0 1 11 10 8 9 5 4 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_6 (b6_0 G b0_6))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 92359890569505 0 1 7 10 11 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 7179474383905 0 1 3 2 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 95247745365025 0 1 3 2 11 10 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 9523385807905 0 1 3 2 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e53 G with r7_9|b7_9
                            · rcases e30 G with r3_6|b3_6
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 70812528288000 2 3 6 11 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 74249515587105 0 1 10 11 3 2 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                  · rcases e31 G with r3_7|b3_7
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 131956796838945 0 1 8 2 3 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 105554043570465 0 1 7 5 4 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e52 G with r7_8|b7_8
                                          · rcases e8 G with r0_10|b0_10
                                            · exact Or.inl (fast9 150634019972385 0 1 7 5 2 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e37 G with r4_7|b4_7
                                              · rcases e46 G with r5_10|b5_10
                                                · exact Or.inl (fast9 129743182924065 0 1 7 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                                · rcases e27 G with r2_11|b2_11
                                                  · rcases e13 G with r1_5|b1_5
                                                    · exact Or.inl (fast9 131943915082785 0 1 5 2 3 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                                    · rcases e25 G with r2_9|b2_9
                                                      · rcases e26 G with r2_10|b2_10
                                                        · rcases e6 G with r0_8|b0_8
                                                          · exact Or.inl (fast9 95147215832865 0 1 7 3 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_0 G r0_8))
                                                          · rcases e20 G with r2_4|b2_4
                                                            · rcases e44 G with r5_8|b5_8
                                                              · exact Or.inl (fast9 71022979457280 2 3 6 11 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
                                                              · rcases e14 G with r1_6|b1_6
                                                                · exact Or.inl (fast9 70371219297825 0 1 6 11 3 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                                                                · rcases e3 G with r0_5|b0_5
                                                                  · exact Or.inl (fast9 94558815274785 0 1 7 3 11 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) (r5_0 G r0_5))
                                                                  · rcases e10 G with r1_2|b1_2
                                                                    · rcases e32 G with r3_8|b3_8
                                                                      · exact Or.inl (fast9 123444205216545 0 1 2 9 8 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                                                      · rcases e1 G with r0_3|b0_3
                                                                        · exact Or.inl (fast9 140739221951265 0 1 2 4 5 7 6 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                                                        · exact Or.inr (fast10 113838163075105 0 1 6 5 4 11 10 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                                                                    · rcases e32 G with r3_8|b3_8
                                                                      · exact Or.inl (fast9 88541623249185 0 1 7 6 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                                      · exact Or.inr (fast10 151341769376545 0 1 2 3 8 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                                            · exact Or.inr (fast10 113911131354145 0 1 3 2 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_0 G b0_8))
                                                        · rcases e32 G with r3_8|b3_8
                                                          · exact Or.inl (fast9 88541623249185 0 1 7 6 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                          · exact Or.inr (fast10 95283852904225 0 1 5 4 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                                      · rcases e48 G with r6_8|b6_8
                                                        · exact Or.inl (fast9 123442561059105 0 1 7 9 8 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                                        · exact Or.inr (fast10 11364610880545 0 1 3 2 9 8 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 99544464765985 0 1 3 2 11 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                              · exact Or.inr (fast10 169614538965025 0 1 8 9 5 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 151334337052705 0 1 8 7 6 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 9523106885665 0 1 3 7 6 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 158356254066465 0 1 7 5 4 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 158618785711905 0 1 8 9 7 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 158330618472225 0 1 7 5 4 3 2 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 r6_11 (r11_0 G r0_11))
                                          · rcases e1 G with r0_3|b0_3
                                            · exact Or.inl (fast9 148731227837985 0 1 7 9 8 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 57608556224545 0 1 11 10 8 9 4 5 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_3 G b3_6) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 95275269501985 0 1 3 2 11 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 9522030798625 0 1 4 5 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 186332934909985 0 1 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 57610419699745 0 1 11 10 8 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 9523385807905 0 1 3 2 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e31 G with r3_7|b3_7
                        · rcases e29 G with r3_5|b3_5
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 92359789930785 0 1 7 10 11 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                            · exact Or.inr (fast10 132667345810465 0 1 3 2 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 132667350003745 0 1 3 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 113903690985505 0 1 3 7 6 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                      · exact Or.inr (fast10 132668687660065 0 1 3 2 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · rcases e48 G with r6_8|b6_8
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 93012617094945 0 1 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                · exact Or.inr (fast10 132667248104545 0 4 5 2 3 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_1 G b1_3) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 186397390873360 1 3 2 5 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
        · rcases e32 G with r3_8|b3_8
          · rcases e25 G with r2_9|b2_9
            · rcases e6 G with r0_8|b0_8
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 73695599023905 0 1 10 11 3 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_2 G r2_8) r2_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 129743181941025 0 1 7 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 111090201557025 0 1 7 6 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_0 G r0_8))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 451781429025 0 1 7 5 4 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_0 G r0_8))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 111090138642465 0 1 7 5 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_0 G r0_8))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 105592580831265 0 1 7 5 4 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_0 G r0_8))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 71022501975585 0 1 7 11 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e20 G with r2_4|b2_4
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 39598781985 0 1 7 5 4 2 3 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 7178309742625 0 1 3 6 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 9523922547745 0 1 3 2 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 10584251118625 0 1 3 2 7 6 4 5 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_0 G b0_9))
                        · exact Or.inr (fast10 57755878162465 0 1 11 10 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 57837481295905 0 1 11 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 8068247729185 0 1 3 2 9 8 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
          · exact Or.inr (fast10 186107498471440 1 3 8 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
    · exact Or.inr (fast10 57610702815265 0 1 11 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
  · rcases e50 G with r6_10|b6_10
    · rcases e43 G with r5_7|b5_7
      · rcases e33 G with r3_9|b3_9
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 105842892364065 0 1 8 9 3 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 111532583192865 0 1 7 6 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 130313612833825 0 1 3 2 8 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 57745845417505 0 1 11 10 8 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 436098184225 0 1 3 2 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
    · exact Or.inr (fast10 186178383323920 1 3 2 8 9 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_1 G b1_11))

theorem b910_361 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b3_11 : G.blue 3 11) (r2_7 : G.red 2 7) (r1_6 : G.red 1 6) (r2_4 : G.red 2 4) (_b5_10 : G.blue 5 10) (r1_3 : G.red 1 3) (b9_10 : G.blue 9 10) (r7_8 : G.red 7 8) (r9_11 : G.red 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e40 G with r4_10|b4_10
  · exact Or.inl (fast9 113611280746785 0 1 7 8 9 11 10 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_0 G r0_2))
  · rcases e44 G with r5_8|b5_8
    · exact Or.inl (fast9 70738924538145 0 1 7 11 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
    · rcases e47 G with r5_11|b5_11
      · exact Or.inl (fast9 105914706692385 0 1 7 8 9 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
      · rcases e8 G with r0_10|b0_10
        · exact Or.inl (fast9 151141241336865 0 1 3 2 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e24 G with r2_8|b2_8
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 92803505862945 0 1 3 10 11 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_0 G r0_2))
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 92803556182305 0 1 6 10 11 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_0 G r0_2))
              · rcases e5 G with r0_7|b0_7
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 106070928602145 0 1 3 2 4 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 123581392499745 0 1 3 2 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 141246713824545 0 1 5 4 2 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 88404435962145 0 1 6 7 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 132377602962465 0 1 3 2 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                              · exact Or.inr (fast10 132240334938145 0 1 5 9 8 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 11649649242145 0 1 5 4 6 7 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 6004541047585 0 1 2 3 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                · rcases e33 G with r3_9|b3_9
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 88404435965985 0 1 6 7 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                    · exact Or.inr (fast10 57611239563265 0 3 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 169832189558785 0 7 6 4 5 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e54 G with r7_10|b7_10
            · rcases e4 G with r0_6|b0_6
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 113595593536065 0 2 3 1 9 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 r9_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                · exact Or.inr (fast10 134363765892385 0 1 9 8 2 3 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 169694195844865 0 6 4 5 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 62236060360960 2 3 11 5 4 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))

theorem b910_362 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (_r1_7 : G.red 1 7) (b3_11 : G.blue 3 11) (r2_7 : G.red 2 7) (r1_6 : G.red 1 6) (r2_4 : G.red 2 4) (b5_10 : G.blue 5 10) (r1_3 : G.red 1 3) (b9_10 : G.blue 9 10) (r7_8 : G.red 7 8) (b9_11 : G.blue 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e3 G with r0_5|b0_5
  · rcases e39 G with r4_9|b4_9
    · exact Or.inl (fast9 508158293025 0 1 3 2 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
    · rcases e40 G with r4_10|b4_10
      · exact Or.inl (fast9 113251049813025 0 1 3 2 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
      · rcases e33 G with r3_9|b3_9
        · exact Or.inl (fast9 297973331745 0 1 3 9 8 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_0 G r0_5))
        · rcases e4 G with r0_6|b0_6
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 92360597321505 0 1 3 10 11 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_0 G r0_5))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 32365565025 0 5 4 2 3 1 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_1 G r1_3) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
              · rcases e5 G with r0_7|b0_7
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 158331941639265 0 5 4 2 3 1 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 94559134025505 0 1 6 7 11 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 183906211305505 0 1 8 9 4 5 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 6887675809825 0 1 8 9 3 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e10 G with r1_2|b1_2
            · rcases e17 G with r1_9|b1_9
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 224690464545 0 1 9 8 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 40921945185 0 5 4 2 3 1 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                  · exact Or.inr (fast10 95220272676865 0 6 7 3 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
              · rcases e29 G with r3_5|b3_5
                · rcases e22 G with r2_6|b2_6
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 434925242145 0 1 6 7 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
                    · exact Or.inr (fast10 113456032863265 0 1 9 2 3 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 129948703820065 0 1 9 4 5 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_0 G b0_6))
                · exact Or.inr (fast10 111274189484065 0 1 9 8 10 11 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
            · exact Or.inr (fast10 8066125349665 0 1 2 3 9 8 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
  · rcases e16 G with r1_8|b1_8
    · rcases e40 G with r4_10|b4_10
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 130032282700065 0 1 8 9 4 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 129757408987425 0 1 8 5 4 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 94559132911905 0 1 6 7 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 113538803173665 0 1 8 9 7 11 10 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_0 G r0_2))
              · exact Or.inr (fast10 57610420691200 2 3 11 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
      · rcases e47 G with r5_11|b5_11
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 123435219224865 0 1 8 9 4 5 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 111051806345505 0 1 6 7 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e24 G with r2_8|b2_8
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150634224813345 0 1 6 7 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 70408243414800 1 6 7 11 5 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_1 G r1_8))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 123147607421985 0 1 3 2 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 132240334086145 0 5 4 9 8 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 57837481304320 2 3 11 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
        · rcases e53 G with r7_9|b7_9
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 289213516065 0 1 8 9 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 370499127585 0 1 6 7 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e25 G with r2_9|b2_9
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 92940407945505 0 1 3 10 11 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 151004339254305 0 1 3 2 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e31 G with r3_7|b3_7
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 289112877345 0 1 8 9 7 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 92940458264865 0 1 6 10 11 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e43 G with r5_7|b5_7
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 371791967265 0 1 3 2 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 132313178453025 0 1 3 2 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 167127653102625 0 1 3 2 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e27 G with r2_11|b2_11
                                          · rcases e39 G with r4_9|b4_9
                                            · exact Or.inl (fast9 132231574390305 0 1 8 9 4 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                            · rcases e12 G with r1_4|b1_4
                                              · exact Or.inl (fast9 111640161945360 1 4 5 7 10 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_1 G r1_8))
                                              · rcases e24 G with r2_8|b2_8
                                                · rcases e26 G with r2_10|b2_10
                                                  · rcases e33 G with r3_9|b3_9
                                                    · exact Or.inl (fast9 298777523745 0 1 3 9 8 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                                                    · rcases e22 G with r2_6|b2_6
                                                      · rcases e21 G with r2_5|b2_5
                                                        · rcases e41 G with r4_11|b4_11
                                                          · exact Or.inl (fast9 131943816901665 0 1 3 2 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                                          · rcases e2 G with r0_4|b0_4
                                                            · exact Or.inl (fast9 435679736865 0 1 3 2 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                                            · rcases e30 G with r3_6|b3_6
                                                              · exact Or.inl (fast9 589540239120 1 3 6 7 5 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_1 G r1_8))
                                                              · exact Or.inr (fast10 186332949471265 0 1 4 5 6 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_3 G b3_6) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                                        · exact Or.inr (fast10 186332865586465 0 1 4 5 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                                      · exact Or.inr (fast10 11583615104545 0 1 4 5 6 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 184271281280545 0 1 4 5 3 2 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                                                · exact Or.inr (fast10 186397290092065 0 1 4 5 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                          · rcases e17 G with r1_9|b1_9
                                            · rcases e18 G with r1_10|b1_10
                                              · exact Or.inl (fast9 150849727038480 1 8 9 2 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_1 G r1_10))
                                              · exact Or.inr (fast10 109367058318625 0 1 10 3 2 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                            · exact Or.inr (fast10 169548135626785 0 1 9 8 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 289918063905 0 1 8 9 2 4 5 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_0 G r0_3))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e17 G with r1_9|b1_9
                                          · rcases e24 G with r2_8|b2_8
                                            · rcases e26 G with r2_10|b2_10
                                              · rcases e2 G with r0_4|b0_4
                                                · exact Or.inl (fast9 435679736865 0 1 3 2 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                                · rcases e19 G with r1_11|b1_11
                                                  · exact Or.inl (fast9 167341595166480 1 8 9 7 5 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_1 G r1_11))
                                                  · exact Or.inr (fast10 64070585024545 0 1 11 9 8 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                              · exact Or.inr (fast10 64070585032960 2 3 11 9 8 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_2 G b2_10))
                                            · exact Or.inr (fast10 11358450426625 0 3 2 8 9 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 167333910126625 0 1 9 5 4 6 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 169904684999425 0 3 2 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e13 G with r1_5|b1_5
                                    · exact Or.inl (fast9 436211058465 0 1 5 4 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 653959583265 0 1 6 7 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 443791456545 0 1 3 6 7 9 8 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 132667332124705 0 1 5 4 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 9522029819425 0 1 5 4 6 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 76384164644385 0 1 6 11 10 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 130032282408225 0 1 8 9 2 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
                                        · rcases e17 G with r1_9|b1_9
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 111705388495905 0 1 3 2 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                            · exact Or.inr (fast10 74394830905345 0 3 10 11 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 167349229821985 0 1 9 8 4 5 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 169905772437760 2 3 5 7 6 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
                              · rcases e18 G with r1_10|b1_10
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 74248441850145 0 1 10 11 7 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 169905203994625 0 7 6 4 5 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 109215271616545 0 1 10 8 9 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 111640963986465 0 1 3 2 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 149096906317825 0 5 4 6 7 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 169905490305280 2 3 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
                      · exact Or.inr (fast10 99398437126945 0 1 2 3 11 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_0 G b0_10))
                · rcases e31 G with r3_7|b3_7
                  · rcases e18 G with r1_10|b1_10
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 74175427905825 0 1 10 11 7 8 9 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 289111775265 0 1 8 9 7 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e22 G with r2_6|b2_6
                              · rcases e12 G with r1_4|b1_4
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 73690372376865 0 1 10 11 8 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 289262733345 0 1 8 9 7 5 4 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast10 130038901580545 0 3 2 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                                · exact Or.inr (fast10 130313607162145 0 1 4 5 8 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 590296200225 0 1 3 2 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 149095568450305 0 3 2 6 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 6896266715905 0 3 2 9 8 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 57902442553600 2 3 11 10 4 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_2 G b2_9))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 289206269985 0 1 8 9 7 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_0 G r0_4))
                        · exact Or.inr (fast10 3659457459745 0 1 10 8 9 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 144396810614305 0 1 10 8 9 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 167843906003200 2 3 7 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
          · rcases e10 G with r1_2|b1_2
            · rcases e26 G with r2_10|b2_10
              · rcases e1 G with r0_3|b0_3
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 111705388495905 0 1 3 2 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 92940407968545 0 1 2 10 11 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 434916268065 0 1 6 7 8 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 22605699105 0 1 6 7 8 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 132239409023265 0 1 6 9 8 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                              · rcases e25 G with r2_9|b2_9
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 130032282408225 0 1 8 9 2 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 132668656410625 0 5 4 6 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 57885831143680 2 3 11 10 8 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9))
                            · exact Or.inr (fast10 132667314234625 0 5 4 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 57610420682785 0 1 11 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 57610420690945 0 3 11 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 64362069172480 2 3 11 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_2 G b2_10))
            · exact Or.inr (fast10 88375271441185 0 1 2 3 11 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · rcases e30 G with r3_6|b3_6
      · rcases e53 G with r7_9|b7_9
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 27186968865 0 1 3 6 7 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
          · rcases e54 G with r7_10|b7_10
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 105554533431585 0 1 3 6 7 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e5 G with r0_7|b0_7
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 113251107485985 0 1 3 6 7 11 10 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 132313178453025 0 1 3 2 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 371791967265 0 1 3 2 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150634978685985 0 1 3 2 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e10 G with r1_2|b1_2
                              · rcases e26 G with r2_10|b2_10
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 111053099185185 0 1 3 2 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_0 G r0_7))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 590296200225 0 1 3 2 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167127653102625 0 1 3 2 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e24 G with r2_8|b2_8
                                        · rcases e39 G with r4_9|b4_9
                                          · exact Or.inl (fast9 436216476705 0 1 3 2 8 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_0 G r0_7))
                                          · rcases e33 G with r3_9|b3_9
                                            · exact Or.inl (fast9 298777523745 0 1 3 9 8 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                                            · rcases e4 G with r0_6|b0_6
                                              · rcases e51 G with r6_11|b6_11
                                                · exact Or.inl (fast9 148435836863265 0 1 2 4 5 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                · rcases e22 G with r2_6|b2_6
                                                  · rcases e27 G with r2_11|b2_11
                                                    · rcases e50 G with r6_10|b6_10
                                                      · exact Or.inl (fast9 131943162446625 0 1 2 4 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                      · exact Or.inr (fast10 113537605783585 0 1 8 9 3 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                                    · exact Or.inr (fast10 169749997975585 0 1 8 4 5 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 169337780799265 0 1 8 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                              · exact Or.inr (fast10 113537637240865 0 1 8 9 3 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                                        · rcases e31 G with r3_7|b3_7
                                          · rcases e17 G with r1_9|b1_9
                                            · exact Or.inl (fast9 654754264080 1 6 3 2 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_1 G r1_9))
                                            · exact Or.inr (fast10 169556723468065 0 1 9 5 4 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 11009739215905 0 1 8 2 3 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 97044797155105 0 1 8 9 11 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 99608888296225 0 1 2 3 11 5 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 94848323878945 0 1 8 9 11 10 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                    · exact Or.inr (fast10 132229169243425 0 1 8 9 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 111341280428065 0 1 8 9 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 94847787139105 0 1 8 9 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 92786202837025 0 1 8 10 11 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 111338582536225 0 1 8 9 10 11 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_363 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (_b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (_r1_7 : G.red 1 7) (b3_11 : G.blue 3 11) (r2_7 : G.red 2 7) (r1_6 : G.red 1 6) (r2_4 : G.red 2 4) (b5_10 : G.blue 5 10) (r1_3 : G.red 1 3) (b9_10 : G.blue 9 10) (b7_8 : G.blue 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · rcases e21 G with r2_5|b2_5
    · rcases e40 G with r4_10|b4_10
      · exact Or.inl (fast9 94559132911905 0 1 6 7 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
      · rcases e1 G with r0_3|b0_3
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 88468860475425 0 1 6 7 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 87962061084705 0 1 6 7 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
            · rcases e26 G with r2_10|b2_10
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 95147534583585 0 1 6 7 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e17 G with r1_9|b1_9
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 76519976666640 1 6 7 11 10 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) r2_4 r4_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 76519983547920 1 6 7 11 10 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) r2_5 r5_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 132166428133665 0 1 9 8 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 131943094225185 0 1 4 5 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                              · rcases e24 G with r2_8|b2_8
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150635076125265 0 2 5 4 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e31 G with r3_7|b3_7
                                    · exact Or.inl (fast9 129744523990305 0 1 4 5 2 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 169541523308545 0 8 9 5 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 57563708596480 2 3 11 10 9 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_2 G b2_8))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 111258846139425 0 1 9 2 10 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                              · exact Or.inr (fast10 111096178634785 0 1 4 5 10 11 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 88006436799265 0 1 2 3 11 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 92610641723425 0 1 9 10 11 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
              · exact Or.inr (fast10 64426493681920 2 3 11 5 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_2 G b2_10))
        · rcases e16 G with r1_8|b1_8
          · rcases e4 G with r0_6|b0_6
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 123147607421985 0 1 3 2 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · rcases e12 G with r1_4|b1_4
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 129744670774305 0 1 4 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 653679527025 0 6 7 2 5 4 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 74395399102465 0 3 10 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 167633983086625 0 1 4 6 7 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
            · exact Or.inr (fast10 57692591038465 0 3 11 10 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 167139817725985 0 1 8 7 6 4 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
    · exact Or.inr (fast10 57545996181760 2 3 11 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
  · exact Or.inr (fast10 57902724686080 2 3 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))

theorem b910_364 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b3_11 : G.blue 3 11) (r2_7 : G.red 2 7) (r1_6 : G.red 1 6) (r2_4 : G.red 2 4) (b5_10 : G.blue 5 10) (b1_3 : G.blue 1 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · rcases e44 G with r5_8|b5_8
    · exact Or.inl (fast9 653966837025 0 1 6 7 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
    · rcases e25 G with r2_9|b2_9
      · rcases e4 G with r0_6|b0_6
        · rcases e34 G with r3_10|b3_10
          · exact Or.inl (fast9 95177599383585 0 1 6 7 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 88580536338465 0 1 6 7 11 5 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
            · rcases e6 G with r0_8|b0_8
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 95177599813665 0 1 6 7 11 10 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
                · rcases e5 G with r0_7|b0_7
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 589255018305 0 6 7 1 5 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 654768932385 0 1 6 5 4 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) r2_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 88550465210145 0 1 6 7 11 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 111705438815265 0 1 6 2 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e31 G with r3_7|b3_7
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 434925733665 0 1 6 7 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 654771029025 0 1 6 2 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 111053235500065 0 1 3 2 10 11 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 6006673257505 0 1 3 2 10 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 151004389573665 0 1 6 2 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 11584692170785 0 1 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e17 G with r1_9|b1_9
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 88550465210145 0 1 6 7 11 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 589540230945 0 1 6 7 5 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 150858411016785 0 2 9 8 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_1 G r1_8) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 150677458723600 1 3 2 6 7 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                                    · exact Or.inr (fast10 167127469929505 0 1 3 2 6 7 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                              · exact Or.inr (fast10 132667318543120 1 3 2 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 11583618429985 0 1 3 2 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 113839500690465 0 1 6 2 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 57692591038720 2 3 11 10 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
                        · exact Or.inr (fast10 57545996181520 1 3 11 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                  · exact Or.inr (fast10 4834681434145 0 1 3 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e52 G with r7_8|b7_8
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 92940458264865 0 1 6 10 11 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · exact Or.inr (fast10 76527836803105 0 1 3 11 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 92404483305505 0 1 3 10 11 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
        · exact Or.inr (fast10 76373285220385 0 1 3 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
      · rcases e52 G with r7_8|b7_8
        · rcases e2 G with r0_4|b0_4
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 94559124682785 0 1 6 7 11 10 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 (r4_0 G r0_4))
            · rcases e5 G with r0_7|b0_7
              · rcases e54 G with r7_10|b7_10
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 111051806345505 0 1 6 7 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e31 G with r3_7|b3_7
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 130396549432065 0 4 2 3 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 654717510945 0 1 5 4 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 92360638298145 0 1 6 10 11 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
                            · exact Or.inr (fast10 113546195706640 1 3 2 9 8 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                        · exact Or.inr (fast10 8066125345825 0 1 3 2 9 8 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 132668123848960 2 3 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                · exact Or.inr (fast10 57901905813760 2 3 11 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
              · exact Or.inr (fast10 372210414625 0 1 3 2 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e50 G with r6_10|b6_10
            · rcases e19 G with r1_11|b1_11
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 111051554687265 0 1 7 6 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                · exact Or.inr (fast10 148803447043105 0 1 3 2 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 62015042897185 0 1 11 3 2 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · rcases e57 G with r8_11|b8_11
              · rcases e43 G with r5_7|b5_7
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 654282261105 0 2 4 5 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 132229168260385 0 1 8 9 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 371673674785 0 1 3 2 9 8 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
              · exact Or.inr (fast10 132310772626465 0 1 3 2 9 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 57902724686080 2 3 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
  · rcases e48 G with r6_8|b6_8
    · rcases e53 G with r7_9|b7_9
      · rcases e31 G with r3_7|b3_7
        · rcases e54 G with r7_10|b7_10
          · rcases e22 G with r2_6|b2_6
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 111051806345505 0 1 6 7 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 105915822934305 0 1 6 8 9 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e4 G with r0_6|b0_6
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 370499127585 0 1 6 7 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 6959776434465 0 1 6 8 9 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 517161092385 0 1 5 4 2 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 362448160545 0 1 6 8 9 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e24 G with r2_8|b2_8
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 53147150092065 0 1 11 7 9 8 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_0 G r0_6))
                                · rcases e52 G with r7_8|b7_8
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 517862737185 0 1 6 3 2 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 132303833532705 0 1 6 8 9 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 59953459578145 0 1 11 3 2 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 70740954591265 0 1 3 11 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 71096864223265 0 1 3 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 362438817825 0 1 6 8 9 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_0 G r0_4))
                                · exact Or.inr (fast10 148867871552545 0 1 3 2 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 132667318546465 0 1 3 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 76373285220385 0 1 3 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
            · exact Or.inr (fast10 9522034127905 0 1 3 2 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 76555235110945 0 1 3 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
        · exact Or.inr (fast10 9523107868705 0 1 3 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 76556053983265 0 1 3 11 10 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
    · exact Or.inr (fast10 76592292769825 0 1 3 11 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_365 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b3_11 : G.blue 3 11) (r2_7 : G.red 2 7) (r1_6 : G.red 1 6) (b2_4 : G.blue 2 4) (r5_7 : G.red 5 7) (r1_8 : G.red 1 8) (b9_10 : G.blue 9 10) (r0_6 : G.red 0 6) (b4_9 : G.blue 4 9) (b3_10 : G.blue 3 10) (r1_11 : G.red 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e33 G with r3_9|b3_9
  · exact Or.inl (fast9 123443953545825 0 2 3 9 8 1 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
  · rcases e28 G with r3_4|b3_4
    · rcases e46 G with r5_10|b5_10
      · exact Or.inl (fast9 75867114408225 0 1 7 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
      · rcases e52 G with r7_8|b7_8
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 94559124556065 0 1 6 7 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 87962061080865 0 1 6 7 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 40388276865 0 2 3 4 5 7 6 1 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_0 G r0_8))
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 32368767585 0 2 3 4 5 1 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                · exact Or.inr (fast10 132602823730465 0 1 5 4 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 57619290661120 2 3 11 10 5 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
    · rcases e11 G with r1_3|b1_3
      · rcases e40 G with r4_10|b4_10
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 129744524097825 0 1 3 5 4 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 94559132911905 0 1 6 7 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167127116362785 0 1 3 2 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 94560424768065 0 2 3 1 11 10 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 (r7_0 G r0_7))
                · exact Or.inr (fast10 186333448660225 0 7 6 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e38 G with r4_8|b4_8
          · exact Or.inl (fast9 23781061185 0 2 3 1 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e6 G with r0_8|b0_8
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 123735407342145 0 2 3 1 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
              · rcases e18 G with r1_10|b1_10
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 129968008856145 0 2 9 8 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_1 G r1_8) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 158765731033665 0 2 3 1 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 158331376775745 0 2 3 1 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 111052562444865 0 2 3 1 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                            · rcases e17 G with r1_9|b1_9
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 129761850438225 0 2 3 8 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_1 G r1_8) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 167497013670465 0 2 3 1 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 158701306524225 0 2 3 1 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 130443871002880 2 3 8 6 7 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_2 G b2_9))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 167126610503025 0 6 7 5 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 111274022828065 0 1 9 8 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 129951366403105 0 1 9 2 3 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 57885012271360 2 3 11 10 8 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9))
                    · rcases e13 G with r1_5|b1_5
                      · rcases e17 G with r1_9|b1_9
                        · rcases e12 G with r1_4|b1_4
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 129744674763345 0 2 3 5 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_1 G r1_5) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e10 G with r1_2|b1_2
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 19486093905 0 2 3 8 1 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_1 G r1_8) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 113252000662065 0 2 1 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 113252001645105 0 2 1 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 590296199745 0 2 3 1 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 76375410745600 2 3 5 11 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 589288571505 0 2 7 6 5 4 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_1 G r1_4) r1_9 (r9_8 G) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 130332195692800 2 3 5 6 7 10 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4))
                                  · exact Or.inr (fast10 186397873169665 0 7 6 4 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186332867805985 0 1 2 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 589826110065 0 2 3 6 7 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 186332928497185 0 1 4 6 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e44 G with r5_8|b5_8
                            · rcases e21 G with r2_5|b2_5
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 123147606438945 0 1 3 2 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 73707284358945 0 1 10 11 7 3 2 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_5 r5_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 186025352123425 0 1 9 2 3 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186057990030625 0 1 9 3 2 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186057991017505 0 1 9 2 3 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 113458691986465 0 1 9 2 3 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 186332864603425 0 1 5 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e5 G with r0_7|b0_7
                  · rcases e3 G with r0_5|b0_5
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 131943099281985 0 2 3 1 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 74321556931185 0 2 10 11 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 123147006784065 0 2 3 1 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 654816854865 0 5 2 3 1 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_2 G r2_5) (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 95212714078785 0 2 3 1 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 59672004993280 2 3 11 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                            · exact Or.inr (fast10 64069765177600 2 3 11 9 8 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 590392345425 0 5 2 3 1 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_2 G r2_5) (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 74393136420385 0 1 10 11 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 74357024445985 0 1 10 11 3 2 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 109212439509025 0 1 10 8 9 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 3662148036385 0 1 10 8 9 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e10 G with r1_2|b1_2
              · rcases e18 G with r1_10|b1_10
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 92361282945585 0 2 1 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 111052562444865 0 2 3 1 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 123581392499265 0 2 3 1 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                        · rcases e13 G with r1_5|b1_5
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 129744673964625 0 2 5 4 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) (r4_1 G r1_4) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 73668778559265 0 1 10 11 7 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_0 G r0_6))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 129744675812385 0 1 3 2 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 113911131231265 0 1 4 2 3 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 93022666842145 0 1 4 10 11 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 149096652562465 0 1 4 7 6 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 8068788355105 0 1 4 5 9 8 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 151157082449185 0 1 5 4 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e53 G with r7_9|b7_9
                        · rcases e51 G with r6_11|b6_11
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 141173310112545 0 1 2 3 8 9 7 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_6 G r6_11) (r6_0 G r0_6))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 148435569226785 0 1 3 2 7 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 158331694297665 0 2 3 1 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e17 G with r1_9|b1_9
                                    · rcases e54 G with r7_10|b7_10
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 148435836617505 0 1 2 3 5 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 129743852865825 0 1 4 5 7 10 11 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 186032322987265 0 8 9 3 2 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 185828325602305 0 8 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 186057990030625 0 1 9 3 2 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186397873169665 0 7 6 4 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e52 G with r7_8|b7_8
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 92803656843825 0 2 1 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                · rcases e31 G with r3_7|b3_7
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 74102949841185 0 1 10 11 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e54 G with r7_10|b7_10
                                      · rcases e17 G with r1_9|b1_9
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 443728234785 0 1 4 5 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e37 G with r4_7|b4_7
                                            · rcases e29 G with r3_5|b3_5
                                              · exact Or.inl (fast9 289112754465 0 1 8 9 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e44 G with r5_8|b5_8
                                                · exact Or.inl (fast9 435675171105 0 1 4 5 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                                · rcases e13 G with r1_5|b1_5
                                                  · rcases e47 G with r5_11|b5_11
                                                    · exact Or.inl (fast9 94559883462945 0 1 4 5 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                                    · rcases e46 G with r5_10|b5_10
                                                      · exact Or.inl (fast9 111052557879585 0 1 4 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                                      · rcases e8 G with r0_10|b0_10
                                                        · exact Or.inl (fast9 150634978685505 0 2 3 1 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                                        · exact Or.inr (fast10 169539680027905 0 8 9 3 2 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 149095498273825 0 1 5 2 3 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 113903701008640 2 3 4 7 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
                                        · exact Or.inr (fast10 167374882293025 0 1 9 3 2 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 130396627083520 2 3 4 6 7 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
                                  · exact Or.inr (fast10 113903415927040 2 3 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
                              · exact Or.inr (fast10 93013802164480 2 3 4 10 11 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
                            · exact Or.inr (fast10 132603407787265 0 7 6 4 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 57610420691200 2 3 11 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                      · exact Or.inr (fast10 132602824713505 0 1 4 5 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 74328712893985 0 1 10 11 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 95219433816865 0 1 2 3 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
      · rcases e5 G with r0_7|b0_7
        · rcases e8 G with r0_10|b0_10
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 150634540053105 0 2 3 5 7 6 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_1 G r1_6) r1_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e53 G with r7_9|b7_9
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 150652252598865 0 2 3 8 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_1 G r1_8) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e3 G with r0_5|b0_5
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 150652254879825 0 5 4 8 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_8 (r8_1 G r1_8) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 113538812608545 0 1 8 9 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 150858411016785 0 2 9 8 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_1 G r1_8) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 123434417260065 0 1 8 9 7 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) r2_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 150922198017825 0 1 8 9 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 150922204284705 0 1 8 9 7 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 113903415927040 2 3 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 151003533947505 0 2 3 7 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 186333740212480 2 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 150858411016785 0 2 9 8 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_1 G r1_8) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · exact Or.inr (fast10 76373119547425 0 1 3 11 10 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 95137831662625 0 1 3 2 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
              · rcases e9 G with r0_11|b0_11
                · rcases e2 G with r0_4|b0_4
                  · rcases e27 G with r2_11|b2_11
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 105567889212705 0 1 8 3 2 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 105842767103265 0 1 8 9 2 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 150634761307425 0 1 6 3 2 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 150647594026785 0 1 8 4 5 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_2 G r2_7) r2_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 129743253471825 0 2 7 6 1 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 71023025324145 0 4 5 11 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 74357024445985 0 1 10 11 3 2 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 76375410745600 2 3 5 11 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                    · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                  · exact Or.inr (fast10 76375407603745 0 1 3 11 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                · exact Or.inr (fast10 186332867802145 0 1 3 2 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e57 G with r8_11|b8_11
            · rcases e53 G with r7_9|b7_9
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 53138953373985 0 1 11 8 9 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · rcases e31 G with r3_7|b3_7
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 92867980691745 0 1 6 10 11 8 9 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_0 G r0_2))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 129777541646625 0 1 7 5 4 10 11 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) (r2_0 G r0_2))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 129777861134625 0 1 6 7 5 10 11 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) (r2_0 G r0_2))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 167496258684705 0 1 6 7 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 123180791761185 0 1 6 7 5 4 11 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_8 G r8_11) (r8_2 G r2_8) (r2_0 G r0_2))
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 123799294980705 0 2 3 7 6 1 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e54 G with r7_10|b7_10
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 158846731441185 0 1 6 2 3 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 11583618429985 0 1 3 2 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                      · exact Or.inr (fast10 9523922547745 0 1 3 2 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 11649931359265 0 1 3 2 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 186332867802145 0 1 3 2 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 11429066847265 0 1 3 2 8 9 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 11584692170785 0 1 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 11585506849825 0 1 3 2 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 169840193385505 0 1 3 2 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 4834681434145 0 1 3 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_366 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b3_11 : G.blue 3 11) (r2_7 : G.red 2 7) (r1_6 : G.red 1 6) (b2_4 : G.blue 2 4) (r5_7 : G.red 5 7) (r1_8 : G.red 1 8) (b9_10 : G.blue 9 10) (_r0_6 : G.red 0 6) (b4_9 : G.blue 4 9) (b3_10 : G.blue 3 10) (b1_11 : G.blue 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · rcases e1 G with r0_3|b0_3
    · rcases e38 G with r4_8|b4_8
      · rcases e26 G with r2_10|b2_10
        · exact Or.inl (fast9 131955896355105 0 1 8 4 5 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
        · rcases e3 G with r0_5|b0_5
          · exact Or.inl (fast9 31232369505 0 3 2 7 6 1 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
          · exact Or.inr (fast10 59953459578145 0 1 11 3 2 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
      · rcases e3 G with r0_5|b0_5
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 654451159665 0 2 3 4 5 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 74321556931185 0 2 10 11 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e5 G with r0_7|b0_7
              · rcases e2 G with r0_4|b0_4
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 289650857505 0 1 8 9 3 2 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                  · rcases e13 G with r1_5|b1_5
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 111052556900385 0 1 5 4 10 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 225326989905 0 2 9 8 1 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_1 G r1_8) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 19168571985 0 2 3 8 1 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_1 G r1_8) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 93013425651825 0 4 5 10 11 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 151140771562065 0 2 7 6 1 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e52 G with r7_8|b7_8
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 150633972171345 0 2 7 6 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_1 G r1_6) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e53 G with r7_9|b7_9
                                        · exact Or.inl (fast9 370449916785 0 3 2 7 9 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) (r4_0 G r0_4))
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 653998957425 0 3 2 7 6 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 169889416618240 2 3 8 4 5 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_2 G b2_10))
                                    · exact Or.inr (fast10 169888596762880 2 3 8 7 6 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_2 G b2_10))
                                · exact Or.inr (fast10 64360092681505 0 1 11 3 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 60035061728545 0 1 11 3 2 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e8 G with r0_10|b0_10
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 88250421123105 0 1 8 9 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 289650861345 0 1 8 9 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 9897273480225 0 1 6 2 3 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e29 G with r3_5|b3_5
                                      · exact Or.inl (fast9 590346212385 0 1 6 2 3 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e9 G with r0_11|b0_11
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 167496208364145 0 2 3 7 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_1 G r1_8) r1_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e48 G with r6_8|b6_8
                                            · exact Or.inl (fast9 14840063265 0 1 8 6 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                            · exact Or.inr (fast10 186251326228240 1 5 4 6 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                                        · exact Or.inr (fast10 186397289235745 0 1 5 3 2 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 186231193569040 1 5 4 6 7 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                                · exact Or.inr (fast10 151157082449185 0 1 5 4 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                            · exact Or.inr (fast10 186334272774160 1 5 4 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 169621146994465 0 1 5 9 8 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 186332930598160 1 5 4 6 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 59953458595105 0 1 11 3 2 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 57611239555105 0 1 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 57827450639905 0 1 11 10 3 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
    · exact Or.inr (fast10 57608404248865 0 1 11 10 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
  · rcases e44 G with r5_8|b5_8
    · rcases e32 G with r3_8|b3_8
      · rcases e22 G with r2_6|b2_6
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 150647957636385 0 1 8 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
          · exact Or.inr (fast10 64360092681505 0 1 11 3 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 57861926835745 0 1 11 10 3 2 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
      · exact Or.inr (fast10 57883284236065 0 1 11 10 8 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_0 G b0_9))
    · exact Or.inr (fast10 57900462986785 0 1 11 10 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_367 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (_r1_7 : G.red 1 7) (b3_11 : G.blue 3 11) (r2_7 : G.red 2 7) (r1_6 : G.red 1 6) (b2_4 : G.blue 2 4) (r5_7 : G.red 5 7) (r1_8 : G.red 1 8) (_b9_10 : G.blue 9 10) (b0_6 : G.blue 0 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e11 G with r1_3|b1_3
  · rcases e17 G with r1_9|b1_9
    · rcases e52 G with r7_8|b7_8
      · rcases e34 G with r3_10|b3_10
        · exact Or.inl (fast9 113474378172705 0 1 9 8 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 151004339253825 0 2 3 1 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e48 G with r6_8|b6_8
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 362982803745 0 1 6 8 9 4 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_0 G r0_2))
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 18579163425 0 1 6 8 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 23463539265 0 2 3 1 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                  · rcases e31 G with r3_7|b3_7
                    · rcases e19 G with r1_11|b1_11
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 111065505499425 0 1 8 6 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 57176490346785 0 1 11 10 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 57210697681185 0 1 11 10 5 7 6 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_0 G r0_2))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 52812651432225 0 1 11 4 5 7 6 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 19115903265 0 1 6 8 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e53 G with r7_9|b7_9
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 132303833532705 0 1 6 8 9 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                        · rcases e54 G with r7_10|b7_10
                                          · rcases e9 G with r0_11|b0_11
                                            · exact Or.inl (fast9 167149221983265 0 1 3 2 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 57618462673185 0 1 11 10 7 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 130038895905025 0 4 5 9 8 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_0 G b0_6))
                                          · rcases e12 G with r1_4|b1_4
                                            · rcases e6 G with r0_8|b0_8
                                              · exact Or.inl (fast9 40674603585 0 2 3 1 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                              · exact Or.inr (fast10 5060319208705 0 6 7 10 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                            · rcases e33 G with r3_9|b3_9
                                              · exact Or.inl (fast9 53284521937185 0 1 11 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                              · exact Or.inr (fast10 9241058563105 0 1 4 2 3 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 95140404413185 0 4 2 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 10411175133985 0 1 2 3 4 5 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_0 G b0_6))
                          · exact Or.inr (fast10 150929616827905 0 4 5 9 8 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                      · exact Or.inr (fast10 64360092681505 0 1 11 3 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 130041311821825 0 4 5 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 169612592711425 0 6 8 9 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e3 G with r0_5|b0_5
        · rcases e12 G with r1_4|b1_4
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 113251044264225 0 1 4 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150634978685505 0 2 3 1 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
              · exact Or.inr (fast10 11356739180545 0 6 7 8 9 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 113286641308705 0 1 4 2 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 113286643405825 0 5 4 2 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 111274181097505 0 1 9 8 10 11 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_6 (b6_0 G b0_6))
  · exact Or.inr (fast10 76373285220385 0 1 3 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))

theorem b910_368 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b3_11 : G.blue 3 11) (r2_7 : G.red 2 7) (r1_6 : G.red 1 6) (b2_4 : G.blue 2 4) (r5_7 : G.red 5 7) (b1_8 : G.blue 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · rcases e7 G with r0_9|b0_9
    · rcases e38 G with r4_8|b4_8
      · rcases e32 G with r3_8|b3_8
        · exact Or.inl (fast9 31194515745 0 1 6 7 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 653959587105 0 1 6 7 2 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e54 G with r7_10|b7_10
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 653647107105 0 1 7 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 88614896074785 0 1 6 7 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 580950296865 0 1 6 7 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74321463017505 0 1 10 11 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 71022978465825 0 1 6 11 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 169539680031760 1 8 9 2 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 428044993825 0 1 8 3 2 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 654234289185 0 1 6 2 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 132240335069440 2 4 5 9 8 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
      · rcases e32 G with r3_8|b3_8
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 653964767265 0 1 6 7 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 10476549334305 0 1 6 7 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
            · rcases e3 G with r0_5|b0_5
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 507621430305 0 1 7 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 653709571665 0 5 7 6 1 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_7 (r7_6 G) (r6_1 G r1_6) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 71022971745825 0 1 6 11 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e4 G with r0_6|b0_6
                        · rcases e37 G with r4_7|b4_7
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 95211959119905 0 1 6 7 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 93020511220240 1 2 3 10 11 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
                          · exact Or.inr (fast10 132604263412240 1 2 3 4 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                        · exact Or.inr (fast10 167606978167585 0 1 2 3 4 5 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                      · exact Or.inr (fast10 148462675247905 0 1 2 3 4 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 111338448320545 0 1 8 9 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
        · rcases e18 G with r1_10|b1_10
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 73668628023585 0 1 10 11 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
            · rcases e9 G with r0_11|b0_11
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 167127214469745 0 2 3 5 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e5 G with r0_7|b0_7
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 167264649229425 0 9 3 2 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 167277534119025 0 9 8 2 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 130396079522385 0 2 7 6 1 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 167277538312305 0 9 8 5 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 111052562444865 0 2 3 1 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 4400035213905 0 2 3 10 1 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_1 G r1_10) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e52 G with r7_8|b7_8
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 76486446415905 0 1 6 11 10 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 94559955137025 0 2 3 6 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 75868240676385 0 1 6 11 10 2 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                            · rcases e4 G with r0_6|b0_6
                                              · rcases e31 G with r3_7|b3_7
                                                · rcases e3 G with r0_5|b0_5
                                                  · rcases e21 G with r2_5|b2_5
                                                    · exact Or.inl (fast9 70370145691425 0 1 6 11 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                                    · rcases e53 G with r7_9|b7_9
                                                      · rcases e1 G with r0_3|b0_3
                                                        · rcases e25 G with r2_9|b2_9
                                                          · exact Or.inl (fast9 70876942866465 0 1 6 11 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                                          · rcases e37 G with r4_7|b4_7
                                                            · rcases e48 G with r6_8|b6_8
                                                              · exact Or.inl (fast9 73695011837985 0 1 10 11 6 8 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                                              · rcases e6 G with r0_8|b0_8
                                                                · rcases e27 G with r2_11|b2_11
                                                                  · exact Or.inl (fast9 70370683544865 0 1 6 11 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                                                  · rcases e58 G with r9_10|b9_10
                                                                    · exact Or.inl (fast9 76280548595745 0 1 6 11 10 9 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                                                    · rcases e13 G with r1_5|b1_5
                                                                      · exact Or.inl (fast9 167126847795825 0 2 3 7 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                                                                      · exact Or.inr (fast10 76308829250320 1 3 2 11 10 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                                                                · exact Or.inr (fast10 76527736141345 0 1 3 11 10 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                                            · exact Or.inr (fast10 169841317454080 2 3 6 7 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10))
                                                        · exact Or.inr (fast10 167413536892705 0 1 8 9 4 5 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 169841884668160 2 3 5 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10))
                                                  · exact Or.inr (fast10 111630506079265 0 1 3 2 10 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 169841065795840 2 3 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10))
                                              · exact Or.inr (fast10 6004541043745 0 1 3 2 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 57176593334865 0 2 11 10 1 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_1 G r1_10) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 186059967504640 2 3 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11))
                                  · rcases e4 G with r0_6|b0_6
                                    · rcases e31 G with r3_7|b3_7
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 94559133042465 0 1 6 7 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) (r4_0 G r0_4))
                                          · rcases e53 G with r7_9|b7_9
                                            · rcases e48 G with r6_8|b6_8
                                              · exact Or.inl (fast9 167488205621025 0 1 6 8 9 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e1 G with r0_3|b0_3
                                                · exact Or.inl (fast9 4400035210065 0 3 2 10 1 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_1 G r1_10) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 92371971189025 0 1 8 10 11 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 151021372514560 2 3 4 5 9 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                                        · exact Or.inr (fast10 93020511216400 1 3 2 10 11 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
                                      · exact Or.inr (fast10 95138703089920 2 3 7 6 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                                    · exact Or.inr (fast10 167156006597665 0 1 3 2 4 5 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                            · exact Or.inr (fast10 113548352692480 2 3 5 9 8 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e27 G with r2_11|b2_11
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 130105615583265 0 1 6 8 9 10 11 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_0 G r0_7))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 167633702879265 0 1 6 7 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 132560994719265 0 1 6 7 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 130361976686625 0 1 6 7 5 10 11 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 131955699638305 0 1 8 6 7 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 564060120865 0 1 8 6 7 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 92921627571745 0 1 8 10 11 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 113812348490785 0 1 8 2 3 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 290603951905 0 1 8 9 5 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e11 G with r1_3|b1_3
                · rcases e22 G with r2_6|b2_6
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 132561565135905 0 1 3 2 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                    · exact Or.inr (fast10 186380113560865 0 1 8 3 2 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 176209746368545 0 1 8 9 5 4 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 186332867802145 0 1 3 2 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e22 G with r2_6|b2_6
            · rcases e31 G with r3_7|b3_7
              · rcases e3 G with r0_5|b0_5
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 123146973238305 0 1 6 2 3 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 9897273480225 0 1 6 2 3 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 123799798305825 0 1 6 2 3 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 620680860705 0 1 6 2 3 4 5 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_7 r7_9 (r9_0 G r0_9))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 620144120865 0 1 6 2 3 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 654503334945 0 1 6 2 3 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 129744579351585 0 1 6 2 3 10 11 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_0 G r0_5))
                                    · rcases e25 G with r2_9|b2_9
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 589757114145 0 1 4 5 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 151004389573665 0 1 6 2 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e4 G with r0_6|b0_6
                                            · rcases e30 G with r3_6|b3_6
                                              · exact Or.inl (fast9 151047339263265 0 1 6 3 2 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
                                              · exact Or.inr (fast10 169622874783760 1 4 5 9 8 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_1 G b1_10))
                                            · exact Or.inr (fast10 129779315725345 0 1 4 2 3 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                      · rcases e4 G with r0_6|b0_6
                                        · rcases e2 G with r0_4|b0_4
                                          · rcases e29 G with r3_5|b3_5
                                            · exact Or.inl (fast9 590346212385 0 1 6 2 3 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                            · rcases e9 G with r0_11|b0_11
                                              · rcases e54 G with r7_10|b7_10
                                                · rcases e1 G with r0_3|b0_3
                                                  · rcases e52 G with r7_8|b7_8
                                                    · rcases e33 G with r3_9|b3_9
                                                      · exact Or.inl (fast9 414255240225 0 1 6 2 3 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                                      · rcases e58 G with r9_10|b9_10
                                                        · exact Or.inl (fast9 10477086200865 0 1 6 2 3 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                        · rcases e59 G with r9_11|b9_11
                                                          · exact Or.inl (fast9 158911155950625 0 1 6 2 3 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                          · rcases e51 G with r6_11|b6_11
                                                            · exact Or.inl (fast9 94559955133185 0 3 2 6 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                                            · exact Or.inr (fast10 169539680031760 1 8 9 2 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_1 G b1_10))
                                                    · exact Or.inr (fast10 74377686688000 2 3 10 11 8 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9))
                                                  · exact Or.inr (fast10 92921625225505 0 1 8 10 11 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                                · exact Or.inr (fast10 11212421551120 1 8 9 2 3 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_1 G b1_10))
                                              · exact Or.inr (fast10 186242674738465 0 1 8 3 2 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 92921627567905 0 1 8 10 11 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 148722000946465 0 1 8 9 2 3 10 11 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_0 G b0_6))
                                  · exact Or.inr (fast10 74328712893985 0 1 10 11 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 92374697535265 0 1 8 10 11 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 169540697098000 1 8 9 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 74320125056545 0 1 10 11 3 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
              · exact Or.inr (fast10 169541523308560 1 8 9 5 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_1 G b1_10))
            · exact Or.inr (fast10 169539644262160 1 8 9 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
    · exact Or.inr (fast10 93059066390305 0 1 8 10 11 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_0 G b0_9))
  · exact Or.inr (fast10 169612559157025 0 1 8 9 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_369 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (b3_11 : G.blue 3 11) (r2_7 : G.red 2 7) (b1_6 : G.blue 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e1 G with r0_3|b0_3
  · rcases e21 G with r2_5|b2_5
    · rcases e40 G with r4_10|b4_10
      · exact Or.inl (fast9 75867115395105 0 1 7 11 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
      · rcases e7 G with r0_9|b0_9
        · rcases e24 G with r2_8|b2_8
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 71022391133985 0 1 7 11 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e22 G with r2_6|b2_6
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 76519948945185 0 1 7 11 10 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e52 G with r7_8|b7_8
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 654819132705 0 1 4 5 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e31 G with r3_7|b3_7
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 74321456293665 0 1 10 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 653647103265 0 1 7 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 361590331425 0 1 7 8 9 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 76309489293345 0 1 7 11 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 111705455592225 0 1 2 6 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 654718624545 0 1 2 5 4 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e8 G with r0_10|b0_10
                                        · exact Or.inl (fast9 150785396593665 0 9 8 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e48 G with r6_8|b6_8
                                          · rcases e43 G with r5_7|b5_7
                                            · exact Or.inl (fast9 653761996065 0 1 7 5 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                            · exact Or.inr (fast10 169768302149665 0 1 6 7 5 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 169685625045025 0 1 6 8 9 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 76373285220880 1 2 3 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_1 G b1_6))
                              · rcases e2 G with r0_4|b0_4
                                · rcases e25 G with r2_9|b2_9
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 76279433463585 0 1 7 11 10 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_0 G r0_4))
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 123443274654465 0 3 2 9 8 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e34 G with r3_10|b3_10
                                          · exact Or.inl (fast9 75867116627745 0 1 7 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                          · rcases e16 G with r1_8|b1_8
                                            · exact Or.inl (fast9 654448940145 0 4 5 2 3 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
                                            · rcases e5 G with r0_7|b0_7
                                              · rcases e26 G with r2_10|b2_10
                                                · exact Or.inl (fast9 111705391760385 0 4 5 2 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                                · exact Or.inr (fast10 111712141784080 1 6 3 2 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
                                              · exact Or.inr (fast10 8068788355105 0 1 4 5 9 8 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 95219484147745 0 1 6 3 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                  · rcases e8 G with r0_10|b0_10
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 71022924687105 0 4 5 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 76373279545360 1 4 5 11 10 8 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_1 G b1_6))
                                    · exact Or.inr (fast10 169737165751585 0 1 6 3 2 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 95137881014305 0 1 6 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 130041311821840 1 4 5 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_1 G b1_6))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e11 G with r1_3|b1_3
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150634975351905 0 4 5 2 3 1 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_1 G r1_3) r1_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 169759714312225 0 1 6 7 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 57692591038480 1 3 11 10 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                    · exact Or.inr (fast10 167560691187745 0 1 6 7 8 9 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
              · rcases e16 G with r1_8|b1_8
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 654450172785 0 3 2 5 4 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 57610987905280 2 3 11 10 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6))
                · exact Or.inr (fast10 95219467371280 1 6 2 3 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8))
          · rcases e18 G with r1_10|b1_10
            · rcases e43 G with r5_7|b5_7
              · rcases e9 G with r0_11|b0_11
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 74321463017505 0 1 10 11 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 74287104394785 0 1 10 11 7 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) r2_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 3952448927265 0 1 10 7 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 93013539815985 0 2 1 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 130396553478945 0 1 2 5 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                              · rcases e31 G with r3_7|b3_7
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 113251849704225 0 1 2 5 4 11 10 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_0 G r0_3))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 3952451016225 0 1 10 7 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 73668630243105 0 1 10 11 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                      · rcases e50 G with r6_10|b6_10
                                        · rcases e22 G with r2_6|b2_6
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 167127650886945 0 1 4 5 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e52 G with r7_8|b7_8
                                              · exact Or.inl (fast9 111705455592225 0 1 2 6 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                              · exact Or.inr (fast10 150655692600865 0 1 6 7 8 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 106132997297185 0 1 6 2 3 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 92393396922145 0 1 6 10 11 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 111052562441025 0 3 2 1 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 580954773025 0 1 6 7 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 76373285220880 1 2 3 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_1 G b1_6))
                      · exact Or.inr (fast10 57837481304320 2 3 11 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
                · exact Or.inr (fast10 176364297951265 0 1 6 4 5 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 57838018044160 2 3 11 10 4 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_2 G b2_8))
            · exact Or.inr (fast10 169694195844880 1 6 4 5 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
        · rcases e24 G with r2_8|b2_8
          · rcases e29 G with r3_5|b3_5
            · rcases e20 G with r2_4|b2_4
              · rcases e22 G with r2_6|b2_6
                · rcases e31 G with r3_7|b3_7
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 76309489293345 0 1 7 11 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 434605888545 0 1 7 2 8 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 73668630124065 0 1 10 11 7 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 224689362465 0 1 9 8 7 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 75867114412065 0 1 7 11 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 361591445025 0 1 7 8 9 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                · exact Or.inr (fast10 130429622716705 0 1 6 4 5 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e28 G with r3_4|b3_4
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 105554533454625 0 1 2 6 7 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                · exact Or.inr (fast10 76384282489360 1 2 3 11 10 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6))
                              · exact Or.inr (fast10 74395393871905 0 1 10 11 3 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 130452174733345 0 1 6 7 8 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 113938026483745 0 1 6 7 3 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 113936952742945 0 1 6 2 3 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 132667295425825 0 1 6 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 132667300667425 0 1 6 4 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 111776574502945 0 1 6 4 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e17 G with r1_9|b1_9
      · rcases e6 G with r0_8|b0_8
        · rcases e8 G with r0_10|b0_10
          · rcases e10 G with r1_2|b1_2
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 150978670109505 0 3 2 1 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e37 G with r4_7|b4_7
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 225223022625 0 1 9 8 5 4 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 150634977706785 0 1 2 3 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 111052563424065 0 3 2 1 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 443465343825 0 3 2 7 1 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_1 G r1_7) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 169548169185040 1 6 9 8 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 130038785673505 0 1 6 9 8 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                · exact Or.inr (fast10 57610672349440 2 3 11 10 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5))
            · exact Or.inr (fast10 76373285220880 1 2 3 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_1 G b1_6))
          · rcases e32 G with r3_8|b3_8
            · rcases e37 G with r4_7|b4_7
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 76309489289505 0 1 7 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e53 G with r7_9|b7_9
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74111002904865 0 1 10 11 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 94803886897185 0 1 9 7 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_0 G r0_8))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 31511058465 0 1 5 4 7 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 245893527585 0 1 9 7 4 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_0 G r0_8))
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 225033295905 0 1 9 8 6 7 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                · rcases e9 G with r0_11|b0_11
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 167148114700065 0 1 7 6 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 167152459994145 0 1 7 2 3 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e52 G with r7_8|b7_8
                                          · rcases e43 G with r5_7|b5_7
                                            · rcases e46 G with r5_10|b5_10
                                              · exact Or.inl (fast9 167333342871585 0 1 9 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e40 G with r4_10|b4_10
                                                · exact Or.inl (fast9 167333341888545 0 1 9 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e28 G with r3_4|b3_4
                                                  · exact Or.inl (fast9 246222845985 0 1 9 6 7 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_0 G r0_8))
                                                  · rcases e57 G with r8_11|b8_11
                                                    · exact Or.inl (fast9 158571601884705 0 1 9 6 7 2 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 r8_11 (r11_0 G r0_11))
                                                    · exact Or.inr (fast10 134793257051425 0 1 5 4 2 3 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_0 G b0_10))
                                            · exact Or.inr (fast10 169325951878945 0 1 5 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 11430039427105 0 1 6 7 8 9 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169599724586785 0 1 6 9 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 179581179369505 0 1 10 8 9 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 169685624588065 0 1 6 8 9 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169694195844880 1 6 4 5 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 169669518460705 0 1 6 7 9 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 169325921404705 0 1 6 7 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169767228178465 0 1 6 4 5 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 150676098545185 0 1 6 4 5 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
      · exact Or.inr (fast10 132667282777360 1 6 4 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
  · exact Or.inr (fast10 167568204931105 0 1 6 4 5 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))

theorem b910_370 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_7 : G.blue 1 7) (r0_11 : G.red 0 11) (r3_10 : G.red 3 10) (r1_3 : G.red 1 3) (r0_8 : G.red 0 8) (b6_9 : G.blue 6 9) (r2_11 : G.red 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e39 G with r4_9|b4_9
  · rcases e42 G with r5_6|b5_6
    · exact Or.inl (fast9 53366133031425 0 2 11 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
    · rcases e37 G with r4_7|b4_7
      · exact Or.inl (fast9 88550951826465 0 1 3 2 11 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_4 G r4_7) r4_9 (r9_8 G) (r8_0 G r0_8))
      · rcases e47 G with r5_11|b5_11
        · exact Or.inl (fast9 88549347505185 0 1 3 2 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
        · rcases e7 G with r0_9|b0_9
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 88581024003105 0 1 3 2 11 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 88615493317665 0 1 3 2 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 92947387725345 0 1 3 10 11 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_4 r4_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 57763021935105 0 2 11 10 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (fast10 76375662403840 2 3 5 11 10 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4))
          · exact Or.inr (fast10 132668123840545 0 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
  · rcases e42 G with r5_6|b5_6
    · rcases e44 G with r5_8|b5_8
      · exact Or.inl (fast9 88001321382945 0 1 3 2 11 7 6 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_0 G r0_8))
      · rcases e2 G with r0_4|b0_4
        · exact Or.inl (fast9 87962667267105 0 1 3 2 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
        · rcases e51 G with r6_11|b6_11
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 87999693468705 0 1 3 2 11 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 88551320466465 0 1 3 2 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 92360713189665 0 1 3 10 11 7 6 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_0 G r0_2))
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 140739473586465 0 1 3 4 5 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
                  · exact Or.inr (fast10 370247637025 0 1 7 6 9 8 5 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) b3_4 (b4_0 G b0_4))
          · exact Or.inr (fast10 95138703081505 0 1 7 6 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
    · rcases e10 G with r1_2|b1_2
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 111091342394145 0 1 2 3 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 111640963990305 0 1 2 3 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e2 G with r0_4|b0_4
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 111052562449185 0 1 2 3 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
              · rcases e41 G with r4_11|b4_11
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 111089337975585 0 1 2 3 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_0 G r0_8))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 113838112703265 0 1 2 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 123733718479905 0 1 3 2 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 105554534545185 0 1 3 6 7 11 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_2 G r2_11) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 92397639186465 0 1 3 10 11 4 5 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_0 G r0_8))
                              · exact Or.inr (fast10 151158208733440 2 3 6 7 5 4 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                          · exact Or.inr (fast10 169905521754145 0 1 7 5 4 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e35 G with r3_11|b3_11
                        · rcases e58 G with r9_10|b9_10
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 96245925568545 0 1 5 4 11 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 78653742711585 0 1 2 11 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 113839517478945 0 1 3 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 113838108521505 0 1 3 2 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 78653738411265 0 5 4 11 2 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 589293901345 0 1 7 6 3 2 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 123147006784065 0 2 3 1 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 123147006788385 0 1 2 3 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e8 G with r0_10|b0_10
                                    · rcases e17 G with r1_9|b1_9
                                      · exact Or.inl (fast9 57763015317105 0 4 11 10 3 2 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e47 G with r5_11|b5_11
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 123147006784545 0 1 3 2 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 146237026812705 0 1 2 3 10 6 7 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_0 G r0_4))
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 70957158000465 0 4 5 11 1 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_1 G r1_11) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                                              · rcases e7 G with r0_9|b0_9
                                                · rcases e38 G with r4_8|b4_8
                                                  · exact Or.inl (fast9 111703509910305 0 1 2 3 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
                                                  · rcases e4 G with r0_6|b0_6
                                                    · rcases e18 G with r1_10|b1_10
                                                      · rcases e37 G with r4_7|b4_7
                                                        · exact Or.inl (fast9 111052973359905 0 1 2 3 10 11 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_6 G) (r6_0 G r0_6))
                                                        · rcases e57 G with r8_11|b8_11
                                                          · rcases e33 G with r3_9|b3_9
                                                            · exact Or.inl (fast9 123514679477025 0 1 2 3 9 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                                            · rcases e59 G with r9_11|b9_11
                                                              · rcases e24 G with r2_8|b2_8
                                                                · exact Or.inl (fast9 123579103982625 0 1 3 2 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                                                · rcases e12 G with r1_4|b1_4
                                                                  · exact Or.inl (fast9 123147607421505 0 2 3 1 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                                                  · exact Or.inr (fast10 9241313301520 1 4 5 2 3 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                                                              · exact Or.inr (fast10 167844157661440 2 3 6 7 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                                                          · exact Or.inr (fast10 151351483244800 2 3 6 7 4 5 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9))
                                                      · exact Or.inr (fast10 11648545277200 1 7 6 3 2 5 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_1 G b1_10))
                                                    · exact Or.inr (fast10 507783780385 0 1 7 5 4 8 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_0 G b0_6))
                                                · rcases e38 G with r4_8|b4_8
                                                  · exact Or.inl (fast9 111089336992545 0 1 2 3 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_0 G r0_8))
                                                  · exact Or.inr (fast10 726729774625 0 1 7 6 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 132667838317840 1 7 6 3 2 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                                    · exact Or.inr (fast10 11583583896865 0 1 6 3 2 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                  · exact Or.inr (fast10 186332900373520 1 6 3 2 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 123735407346465 0 1 2 3 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 130314486218785 0 1 7 6 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                              · rcases e19 G with r1_11|b1_11
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 127032248124705 0 1 10 3 2 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_4 r4_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 3661050710305 0 1 10 8 9 7 6 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_0 G b0_5))
                                    · exact Or.inr (fast10 589293901345 0 1 7 6 3 2 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 130314486218785 0 1 7 6 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 57747826081825 0 1 11 10 8 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 57747826090240 2 3 11 10 8 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
                      · exact Or.inr (fast10 443262806305 0 1 7 6 4 9 8 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                · rcases e4 G with r0_6|b0_6
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 129744673854465 0 4 5 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e31 G with r3_7|b3_7
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 113251048833825 0 1 2 3 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 113839450374945 0 1 2 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                            · rcases e1 G with r0_3|b0_3
                              · rcases e3 G with r0_5|b0_5
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 75904965894945 0 1 2 11 10 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 129744670901025 0 1 2 3 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 70370197009185 0 1 2 11 7 6 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 148804572094720 2 3 6 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
                                  · exact Or.inr (fast10 76375669285120 2 3 4 11 10 8 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5))
                                · exact Or.inr (fast10 113903415918625 0 1 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                              · exact Or.inr (fast10 113250578835745 0 1 7 6 4 11 10 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 113903415927040 2 3 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
                      · exact Or.inr (fast10 148667166695680 2 3 9 7 6 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
                  · exact Or.inr (fast10 113903510290465 0 1 7 5 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
            · rcases e59 G with r9_11|b9_11
              · rcases e47 G with r5_11|b5_11
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 123733719462945 0 1 3 2 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 158909500637985 0 1 2 3 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 123733718483745 0 1 2 3 5 4 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 167569027366945 0 1 7 6 5 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                    · exact Or.inr (fast10 434672142625 0 1 7 6 8 9 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_4 (b4_0 G b0_4))
                · exact Or.inr (fast10 113903411003425 0 1 7 6 5 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
              · exact Or.inr (fast10 130314485235745 0 1 7 6 8 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
      · rcases e35 G with r3_11|b3_11
        · rcases e41 G with r4_11|b4_11
          · rcases e29 G with r3_5|b3_5
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 105593788772385 0 1 3 5 4 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 106143410368545 0 1 3 5 4 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e8 G with r0_10|b0_10
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 106141531322145 0 1 3 5 4 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_2 G r2_11) r2_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 87962062063905 0 1 6 7 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 113838112714785 0 1 3 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 123147006784545 0 1 3 2 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 115450738716705 0 1 3 5 4 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 70957157016945 0 5 4 11 2 3 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) (r3_1 G r1_3) r1_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 130330788114465 0 1 3 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 129744676073505 0 1 3 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 57763020829185 0 2 11 10 5 4 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_0 G r0_8))
                                          · rcases e47 G with r5_11|b5_11
                                            · rcases e52 G with r7_8|b7_8
                                              · exact Or.inl (fast9 129783179784225 0 1 3 4 5 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_0 G r0_8))
                                              · exact Or.inr (fast10 113630238491425 0 1 2 3 9 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 150976865911585 0 1 2 3 9 4 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 9241315521040 1 2 3 4 5 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                                · rcases e33 G with r3_9|b3_9
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 95146412831745 0 5 4 2 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e1 G with r0_3|b0_3
                                      · rcases e19 G with r1_11|b1_11
                                        · rcases e4 G with r0_6|b0_6
                                          · exact Or.inl (fast9 70958000205825 0 6 7 11 4 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 7179479548705 0 1 2 4 5 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 186334560059920 1 2 4 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                                      · exact Or.inr (fast10 7176946231585 0 1 6 4 5 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 6896265736720 1 2 3 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e31 G with r3_7|b3_7
                          · rcases e26 G with r2_10|b2_10
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 140739220945185 0 1 3 5 4 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 140738619201825 0 1 6 7 3 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 140960833427745 0 1 9 8 3 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 80479103842305 0 8 9 11 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 130314486218785 0 1 7 6 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 573221454625 0 1 2 3 8 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 4833862550305 0 1 2 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 581274518305 0 1 2 3 7 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 130038870115105 0 1 2 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e30 G with r3_6|b3_6
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 123733717366305 0 1 3 5 4 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 11585512014625 0 1 2 4 5 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 11583618433825 0 1 2 3 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 105593189117985 0 1 3 6 7 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 11583618433825 0 1 2 3 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 169905490296865 0 1 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e50 G with r6_10|b6_10
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 76456692559905 0 1 3 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e8 G with r0_10|b0_10
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 162729423286305 0 1 3 10 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 94598919631905 0 1 3 2 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e2 G with r0_4|b0_4
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 123147606438945 0 1 3 2 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 70957993584465 0 6 7 11 1 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_1 G r1_11) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 127545052311585 0 1 3 10 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 95140660130320 1 2 3 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                            · exact Or.inr (fast10 654820655905 0 1 2 3 5 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                          · exact Or.inr (fast10 517985420065 0 1 2 3 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 186332966367760 1 2 3 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 11583649891105 0 1 2 3 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 9241314538000 1 2 3 5 4 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
          · rcases e33 G with r3_9|b3_9
            · rcases e3 G with r0_5|b0_5
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 141035820824865 0 1 3 9 8 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
                · rcases e28 G with r3_4|b3_4
                  · rcases e26 G with r2_10|b2_10
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 87962064287265 0 1 6 7 11 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 111639087236865 0 5 4 3 10 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 111276856902160 1 2 9 8 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7))
                    · exact Or.inr (fast10 74185517105680 1 2 10 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                  · exact Or.inr (fast10 95140656198160 1 2 3 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
              · exact Or.inr (fast10 113903415918625 0 1 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
            · exact Or.inr (fast10 130041560707600 1 2 3 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_1 G b1_7))
        · exact Or.inr (fast10 76375944344080 1 2 3 11 10 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_1 G b1_7))

theorem b910_371 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_7 : G.blue 1 7) (r0_11 : G.red 0 11) (r3_10 : G.red 3 10) (_r1_3 : G.red 1 3) (r0_8 : G.red 0 8) (b6_9 : G.blue 6 9) (b2_11 : G.blue 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · rcases e10 G with r1_2|b1_2
    · rcases e42 G with r5_6|b5_6
      · exact Or.inl (fast9 158331945960225 0 1 2 3 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
      · rcases e31 G with r3_7|b3_7
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 111091342394145 0 1 2 3 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 113839450374945 0 1 2 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
            · rcases e3 G with r0_5|b0_5
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 111640963990305 0 1 2 3 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e20 G with r2_4|b2_4
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 94559124617505 0 1 6 7 11 10 3 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e29 G with r3_5|b3_5
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 113251116417825 0 1 2 6 7 11 10 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_0 G r0_5))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 130330782880545 0 1 2 4 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_3 G r3_4) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 150634977583905 0 1 2 4 5 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 158331944854305 0 1 2 4 5 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 134729701545505 0 1 7 6 3 2 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                      · exact Or.inr (fast10 148846442490145 0 1 6 4 5 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                  · rcases e13 G with r1_5|b1_5
                    · rcases e18 G with r1_10|b1_10
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 94559082721905 0 2 3 7 11 10 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_1 G r1_10) r1_5 (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 148868734519585 0 1 7 6 8 9 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_0 G b0_4))
                      · exact Or.inr (fast10 169686161885200 1 7 6 8 9 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 95140658218000 1 5 4 2 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
              · rcases e21 G with r2_5|b2_5
                · rcases e41 G with r4_11|b4_11
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 158331943871265 0 1 2 5 4 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 132560753546785 0 1 7 6 3 2 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_0 G b0_5))
                  · exact Or.inr (fast10 113903415918625 0 1 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                · exact Or.inr (fast10 148868744349985 0 1 7 6 8 9 10 11 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) b2_5 (b5_0 G b0_5))
        · exact Or.inr (fast10 186333740212480 2 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
    · exact Or.inr (fast10 57611239555600 1 2 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
  · rcases e43 G with r5_7|b5_7
    · rcases e12 G with r1_4|b1_4
      · exact Or.inl (fast9 113251044264225 0 1 4 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
      · exact Or.inr (fast10 95140656067600 1 4 3 2 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
    · exact Or.inr (fast10 186334308409600 2 3 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))

theorem b910_372 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (b1_7 : G.blue 1 7) (r0_11 : G.red 0 11) (r3_10 : G.red 3 10) (r1_3 : G.red 1 3) (b0_8 : G.blue 0 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e59 G with r9_11|b9_11
  · rcases e21 G with r2_5|b2_5
    · rcases e38 G with r4_8|b4_8
      · exact Or.inl (fast9 158909500634145 0 1 3 2 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 92360713189665 0 1 3 10 11 7 6 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_0 G r0_2))
        · rcases e41 G with r4_11|b4_11
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 105554534414625 0 1 3 6 7 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
            · rcases e25 G with r2_9|b2_9
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 158699049464865 0 1 3 2 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_0 G r0_11))
                · rcases e23 G with r2_7|b2_7
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 158910937838625 0 1 3 2 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 74255696209680 1 3 10 11 4 5 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_1 G r1_8))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 150634223830305 0 1 6 7 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 151141241336865 0 1 3 2 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 92360596338465 0 1 3 10 11 7 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) r2_5 (r5_4 G) (r4_0 G r0_4))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 133590668424225 0 1 3 2 5 4 11 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_9 G r9_11) r9_10 (r10_0 G r0_10))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e51 G with r6_11|b6_11
                                    · rcases e57 G with r8_11|b8_11
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 150634825266465 0 1 3 5 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_2 G r2_5) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e35 G with r3_11|b3_11
                                          · rcases e26 G with r2_10|b2_10
                                            · rcases e19 G with r1_11|b1_11
                                              · rcases e49 G with r6_9|b6_9
                                                · exact Or.inl (fast9 158846513329185 0 1 3 2 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                · rcases e47 G with r5_11|b5_11
                                                  · rcases e20 G with r2_4|b2_4
                                                    · rcases e4 G with r0_6|b0_6
                                                      · exact Or.inl (fast9 123147607421985 0 1 3 2 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                                      · rcases e39 G with r4_9|b4_9
                                                        · exact Or.inl (fast9 151075474977825 0 1 3 2 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                                        · rcases e22 G with r2_6|b2_6
                                                          · rcases e37 G with r4_7|b4_7
                                                            · exact Or.inl (fast9 150634821399585 0 1 3 2 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                            · rcases e43 G with r5_7|b5_7
                                                              · exact Or.inl (fast9 158331694298145 0 1 3 2 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                                              · rcases e24 G with r2_8|b2_8
                                                                · rcases e10 G with r1_2|b1_2
                                                                  · rcases e53 G with r7_9|b7_9
                                                                    · exact Or.inl (fast9 151076883923745 0 1 2 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                                                    · rcases e5 G with r0_7|b0_7
                                                                      · exact Or.inl (fast9 123147859080225 0 1 3 2 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                                                      · rcases e40 G with r4_10|b4_10
                                                                        · exact Or.inl (fast9 115450138067745 0 1 2 6 7 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                                                                        · exact Or.inr (fast10 9458397171745 0 1 7 6 3 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                                                  · exact Or.inr (fast10 663443882785 0 1 2 3 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                                                · exact Or.inr (fast10 653965027105 0 1 6 7 5 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                                          · exact Or.inr (fast10 662305269025 0 1 7 6 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 434923800865 0 1 6 7 8 9 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_4 (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 148868995612705 0 1 6 7 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 57197817659425 0 1 11 10 8 7 6 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 7176950793505 0 1 6 3 2 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 95137881014305 0 1 6 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 113822062477345 0 1 6 7 8 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 95138703081505 0 1 7 6 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 113284117841185 0 1 6 3 2 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e28 G with r3_4|b3_4
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 123147606438945 0 1 3 2 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 73669584168720 1 3 10 11 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_1 G r1_6))
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 158845075994145 0 1 3 4 5 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 169841065787425 0 1 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 11584406966305 0 1 7 6 3 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 169337781778465 0 1 8 4 5 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 662339802145 0 1 7 2 3 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 524867425825 0 1 7 6 3 2 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_0 G b0_8))
          · rcases e7 G with r0_9|b0_9
            · rcases e23 G with r2_7|b2_7
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 158910937838625 0 1 3 2 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                · rcases e8 G with r0_10|b0_10
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 151115572196385 0 1 3 2 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 151020519227425 0 1 7 6 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact Or.inr (fast10 169768050491425 0 1 7 6 5 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e28 G with r3_4|b3_4
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 149052549587745 0 1 2 5 4 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                  · exact Or.inr (fast10 150677207057185 0 1 2 7 6 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                · exact Or.inr (fast10 76375952400640 2 3 4 11 10 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (fast10 132668122857505 0 1 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
    · rcases e28 G with r3_4|b3_4
      · rcases e33 G with r3_9|b3_9
        · rcases e42 G with r5_6|b5_6
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 158909601165345 0 1 3 4 5 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_6 r6_8 (r8_9 G) r9_11 (r11_0 G r0_11))
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 140739473586465 0 1 3 4 5 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
              · exact Or.inr (fast10 150676921714465 0 1 7 6 4 5 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
          · rcases e27 G with r2_11|b2_11
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 141244300015905 0 1 3 4 5 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 141035820824865 0 1 3 9 8 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
                · rcases e26 G with r2_10|b2_10
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 132375187306785 0 1 3 4 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 141027230898465 0 1 8 9 3 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 141245703797025 0 1 3 6 7 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 140739471497505 0 1 5 4 3 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e35 G with r3_11|b3_11
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 131943011465505 0 1 3 4 5 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 106207360595745 0 1 3 6 7 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 111671162975265 0 1 3 2 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                                      · rcases e1 G with r0_3|b0_3
                                        · rcases e41 G with r4_11|b4_11
                                          · rcases e14 G with r1_6|b1_6
                                            · exact Or.inl (fast9 95177599387425 0 1 6 7 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                                            · rcases e47 G with r5_11|b5_11
                                              · rcases e37 G with r4_7|b4_7
                                                · exact Or.inl (fast9 140738905389345 0 1 3 6 7 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                                · rcases e12 G with r1_4|b1_4
                                                  · exact Or.inl (fast9 131943090047265 0 1 4 3 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                                  · rcases e32 G with r3_8|b3_8
                                                    · exact Or.inl (fast9 74320119755265 0 2 10 11 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_0 G r0_9))
                                                    · rcases e5 G with r0_7|b0_7
                                                      · exact Or.inl (fast9 73669834863105 0 2 10 11 5 4 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) (r7_0 G r0_7))
                                                      · exact Or.inr (fast10 582660351265 0 1 4 5 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                              · rcases e39 G with r4_9|b4_9
                                                · rcases e46 G with r5_10|b5_10
                                                  · exact Or.inl (fast9 164376995116065 0 1 3 2 10 5 4 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_9 r9_11 (r11_0 G r0_11))
                                                  · rcases e54 G with r7_10|b7_10
                                                    · exact Or.inl (fast9 130362257190945 0 1 3 6 7 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_0 G r0_9))
                                                    · exact Or.inr (fast10 93021347971105 0 1 7 10 11 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                                                · exact Or.inr (fast10 151020520210465 0 1 7 6 9 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 151020519227425 0 1 7 6 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 516306610465 0 1 7 5 4 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e32 G with r3_8|b3_8
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 131941452302625 0 1 6 3 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                        · rcases e41 G with r4_11|b4_11
                                          · rcases e17 G with r1_9|b1_9
                                            · exact Or.inl (fast9 132147560401185 0 1 9 3 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                            · rcases e1 G with r0_3|b0_3
                                              · rcases e12 G with r1_4|b1_4
                                                · exact Or.inl (fast9 131943090047265 0 1 4 3 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                                · rcases e31 G with r3_7|b3_7
                                                  · rcases e51 G with r6_11|b6_11
                                                    · rcases e3 G with r0_5|b0_5
                                                      · exact Or.inl (fast9 73668983550465 0 2 10 11 6 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_0 G r0_5))
                                                      · rcases e19 G with r1_11|b1_11
                                                        · rcases e24 G with r2_8|b2_8
                                                          · exact Or.inl (fast9 106068517861665 0 1 3 4 5 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                                          · rcases e37 G with r4_7|b4_7
                                                            · exact Or.inl (fast9 131942838450465 0 1 3 4 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                                            · rcases e29 G with r3_5|b3_5
                                                              · rcases e57 G with r8_11|b8_11
                                                                · rcases e49 G with r6_9|b6_9
                                                                  · exact Or.inl (fast9 132310829644065 0 1 3 6 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                                                  · rcases e53 G with r7_9|b7_9
                                                                    · exact Or.inl (fast9 141181279287585 0 1 3 6 7 9 8 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                                                    · rcases e39 G with r4_9|b4_9
                                                                      · exact Or.inl (fast9 132310762797345 0 1 3 4 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                                                      · rcases e25 G with r2_9|b2_9
                                                                        · exact Or.inl (fast9 106132942371105 0 1 3 4 5 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                                        · rcases e8 G with r0_10|b0_10
                                                                          · rcases e50 G with r6_10|b6_10
                                                                            · exact Or.inl (fast9 115450739699745 0 1 3 4 5 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                                                            · rcases e40 G with r4_10|b4_10
                                                                              · exact Or.inl (fast9 115450138079265 0 1 3 6 7 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                                                                              · exact Or.inr (fast10 6224287762465 0 1 7 6 10 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_0 G b0_9))
                                                                          · exact Or.inr (fast10 11584657491745 0 1 6 7 4 5 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                                                · rcases e50 G with r6_10|b6_10
                                                                  · rcases e40 G with r4_10|b4_10
                                                                    · exact Or.inl (fast9 164929013624865 0 1 3 5 4 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                                                    · exact Or.inr (fast10 149161332047905 0 1 5 6 7 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                                  · exact Or.inr (fast10 149161366454305 0 1 4 5 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                              · exact Or.inr (fast10 727265277985 0 1 4 6 7 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                                        · exact Or.inr (fast10 57885012262945 0 1 11 10 8 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                                                    · exact Or.inr (fast10 132668692037665 0 1 4 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 727867155745 0 1 4 5 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 507687315745 0 1 7 6 4 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 132668405973025 0 1 5 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 726728541985 0 1 7 6 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 132668123840545 0 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 150676920366625 0 1 7 6 5 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 111705388495905 0 1 3 2 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 111671162975265 0 1 3 2 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                              · rcases e2 G with r0_4|b0_4
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 111052562445345 0 1 3 2 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 144654506284065 0 1 10 2 3 4 5 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 150676922455585 0 1 7 6 3 2 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 662369039905 0 1 7 5 4 2 3 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 589290952225 0 1 7 6 3 2 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                            · rcases e35 G with r3_11|b3_11
                              · rcases e57 G with r8_11|b8_11
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 123798143972385 0 1 3 2 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 662306248225 0 1 7 6 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 150676922455585 0 1 7 6 3 2 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                · exact Or.inr (fast10 169359744386320 1 7 6 3 2 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_1 G b1_10))
                              · exact Or.inr (fast10 150676920366625 0 1 7 6 5 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                        · exact Or.inr (fast10 726729774625 0 1 7 6 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e7 G with r0_9|b0_9
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 97376622638625 0 1 6 7 11 2 3 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_0 G r0_9))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 140739221928225 0 1 3 4 5 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 88615744975905 0 1 3 2 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e31 G with r3_7|b3_7
                                · rcases e13 G with r1_5|b1_5
                                  · exact Or.inl (fast9 132559874053665 0 1 5 4 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 123799831852065 0 1 3 2 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e47 G with r5_11|b5_11
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 123799580393505 0 1 4 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                          · rcases e8 G with r0_10|b0_10
                                            · exact Or.inl (fast9 116028547018785 0 1 3 4 5 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_0 G r0_10))
                                            · exact Or.inr (fast10 11366501124385 0 1 4 5 9 8 7 6 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_10 (b10_0 G b0_10))
                                        · exact Or.inr (fast10 130404677846305 0 1 7 6 2 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_5 G b5_11) b5_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 167169596131105 0 1 7 6 4 5 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 97375502956065 0 1 4 5 11 2 3 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 150677174113825 0 1 6 7 3 2 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 9940253243425 0 1 4 5 6 7 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_0 G b0_8))
                          · exact Or.inr (fast10 95220305757985 0 1 7 6 11 10 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 9522821531425 0 1 7 6 4 5 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 9458397021985 0 1 7 6 4 5 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 150676921714465 0 1 7 6 4 5 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · exact Or.inr (fast10 662304032545 0 1 7 6 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 662306121505 0 1 7 6 4 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
  · exact Or.inr (fast10 151157958049825 0 1 7 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
end WildCycles.Offset
