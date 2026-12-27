import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_394 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (r1_3 : G.red 1 3) (b0_4 : G.blue 0 4) (_r1_6 : G.red 1 6) (r1_5 : G.red 1 5) (b3_8 : G.blue 3 8) (r2_10 : G.red 2 10) (r2_9 : G.red 2 9) (b1_11 : G.blue 1 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e43 G with r5_7|b5_7
  · rcases e30 G with r3_6|b3_6
    · rcases e5 G with r0_7|b0_7
      · rcases e41 G with r4_11|b4_11
        · exact Or.inl (fast9 111053099185185 0 1 3 2 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_0 G r0_7))
        · rcases e38 G with r4_8|b4_8
          · exact Or.inl (fast9 371791967265 0 1 3 2 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_0 G r0_7))
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 8797509073185 0 1 3 6 7 5 4 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_0 G r0_2))
            · rcases e7 G with r0_9|b0_9
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 581236177185 0 1 3 6 7 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e50 G with r6_10|b6_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 111630562113825 0 1 3 6 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 551171864865 0 1 3 6 7 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 131942810925345 0 1 3 6 7 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 7216705865505 0 1 5 7 6 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e23 G with r2_7|b2_7
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 653995829025 0 1 5 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 57745845417505 0 1 11 10 8 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 53357462578465 0 1 11 7 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 52812085622305 0 1 11 7 6 2 3 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 59954616205345 0 1 11 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
              · rcases e20 G with r2_4|b2_4
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 6599623341345 0 1 5 4 2 10 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_3 G r3_10) r3_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 434925741840 1 3 6 7 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_1 G r1_5))
                    · exact Or.inr (fast10 57885012262945 0 1 11 10 8 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 53503565661985 0 1 11 7 6 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 57611239555105 0 1 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 53357546463265 0 1 11 7 6 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
  · exact Or.inr (fast10 57610702815265 0 1 11 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))

theorem b910_395 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (b7_11 : G.blue 7 11) (b1_3 : G.blue 1 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e26 G with r2_10|b2_10
    · rcases e19 G with r1_11|b1_11
      · rcases e29 G with r3_5|b3_5
        · rcases e7 G with r0_9|b0_9
          · rcases e23 G with r2_7|b2_7
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 57829167727905 0 1 11 10 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e9 G with r0_11|b0_11
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 158331405747585 0 4 5 3 2 7 6 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_1 G r1_6) r1_11 (r11_0 G r0_11))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 57827445994785 0 1 11 10 2 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 57177027213345 0 1 11 10 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                          · exact Or.inr (fast10 167570889244705 0 1 6 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                        · exact Or.inr (fast10 148724421894160 1 3 8 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
                    · exact Or.inr (fast10 148806024831760 1 3 2 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
                · rcases e32 G with r3_8|b3_8
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 57827445994785 0 1 11 10 2 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 185851947922465 0 1 3 2 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 176285194596385 0 1 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
            · rcases e12 G with r1_4|b1_4
              · rcases e6 G with r0_8|b0_8
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 149052549453345 0 1 4 5 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 76519137506865 0 4 1 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_1 G r1_4) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 92787021717760 2 3 8 10 11 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                · exact Or.inr (fast10 662876664865 0 1 3 2 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 95138904417040 1 3 2 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4))
          · rcases e22 G with r2_6|b2_6
            · rcases e34 G with r3_10|b3_10
              · rcases e16 G with r1_8|b1_8
                · rcases e27 G with r2_11|b2_11
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 9083862481185 0 1 8 9 4 5 3 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_2 G r2_10) (r2_0 G r0_2))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 57176593335585 0 1 11 10 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 57174714316065 0 1 11 10 2 6 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_3 G r3_6) r3_5 (r5_4 G) (r4_0 G r0_4))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 167413536552225 0 1 8 9 2 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 132668911264000 2 3 6 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                            · exact Or.inr (fast10 186332934909985 0 1 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 132668860675105 0 1 3 2 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 88649863017505 0 1 3 2 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 93060794417185 0 1 8 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
              · exact Or.inr (fast10 93047909527585 0 1 3 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 132668939318305 0 1 3 2 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · rcases e17 G with r1_9|b1_9
          · rcases e6 G with r0_8|b0_8
            · rcases e20 G with r2_4|b2_4
              · rcases e4 G with r0_6|b0_6
                · rcases e25 G with r2_9|b2_9
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 57619284755745 0 1 11 10 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 57616995255585 0 1 11 10 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 151046248744305 0 6 7 3 2 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 57176910857505 0 1 11 10 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 57763020801825 0 1 11 10 5 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 111639672128625 0 7 6 2 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 111639088202865 0 4 5 2 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 167570838664225 0 1 3 2 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                            · exact Or.inr (fast10 76374090522880 2 3 7 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_2 G b2_6))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 111639088202865 0 4 5 2 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 11036041557025 0 1 3 2 5 4 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 132668942721280 2 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                · exact Or.inr (fast10 148806024835105 0 1 3 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 130041027109120 2 3 5 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
            · exact Or.inr (fast10 150678026924065 0 1 3 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
          · exact Or.inr (fast10 132668942721040 1 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
      · rcases e31 G with r3_7|b3_7
        · rcases e24 G with r2_8|b2_8
          · rcases e29 G with r3_5|b3_5
            · rcases e22 G with r2_6|b2_6
              · rcases e5 G with r0_7|b0_7
                · rcases e8 G with r0_10|b0_10
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 289466315265 0 2 8 9 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 150634825470465 0 2 4 5 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 225761985825 0 1 9 8 2 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 151139902440705 0 4 5 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 150634223849985 0 2 6 7 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 589856655105 0 4 5 3 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 167127213557505 0 4 5 3 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 176268014728225 0 1 3 2 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 150884185341985 0 1 9 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167127213557505 0 4 5 3 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 176405453550625 0 1 3 2 4 5 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 64361250291745 0 1 11 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 57611239555105 0 1 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 186332934906640 1 3 2 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
            · rcases e17 G with r1_9|b1_9
              · rcases e4 G with r0_6|b0_6
                · rcases e53 G with r7_9|b7_9
                  · rcases e6 G with r0_8|b0_8
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 148641452938785 0 1 9 7 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 207392036385 0 1 9 7 3 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 150856439039265 0 1 9 8 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 150840325658145 0 1 9 7 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 10102845691425 0 1 9 7 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 150870389970465 0 1 9 7 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 245895747105 0 1 9 7 3 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                                        · rcases e15 G with r1_7|b1_7
                                          · rcases e59 G with r9_11|b9_11
                                            · exact Or.inl (fast9 151140704470305 0 1 7 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e32 G with r3_8|b3_8
                                              · exact Or.inl (fast9 225066965025 0 1 9 8 3 7 6 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_0 G r0_4))
                                              · rcases e5 G with r0_7|b0_7
                                                · rcases e3 G with r0_5|b0_5
                                                  · exact Or.inl (fast9 590023447665 0 5 4 2 3 7 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_1 G r1_7) r1_9 (r9_8 G) (r8_0 G r0_8))
                                                  · exact Or.inr (fast10 105915917873185 0 1 3 8 9 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 148806276493345 0 1 3 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                          · rcases e25 G with r2_9|b2_9
                                            · rcases e27 G with r2_11|b2_11
                                              · rcases e33 G with r3_9|b3_9
                                                · exact Or.inl (fast9 150840694294305 0 1 9 3 7 6 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_7 (r7_6 G) (r6_2 G r2_6) r2_11 (r11_10 G) (r10_0 G r0_10))
                                                · exact Or.inr (fast10 111276856909840 1 3 9 8 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7))
                                              · exact Or.inr (fast10 70805379097360 1 3 2 11 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                                            · exact Or.inr (fast10 176220770083600 1 3 2 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_1 G b1_11))
                                  · exact Or.inr (fast10 186332934906640 1 3 2 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 64361250291745 0 1 11 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 130041027109120 2 3 5 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                    · exact Or.inr (fast10 150678026924065 0 1 3 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact Or.inr (fast10 186334559084560 1 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 148806024835105 0 1 3 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 132668942721040 1 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
          · exact Or.inr (fast10 176285194593040 1 3 2 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_1 G b1_11))
        · exact Or.inr (fast10 186333740212240 1 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
    · rcases e4 G with r0_6|b0_6
      · rcases e32 G with r3_8|b3_8
        · rcases e17 G with r1_9|b1_9
          · rcases e35 G with r3_11|b3_11
            · rcases e15 G with r1_7|b1_7
              · rcases e3 G with r0_5|b0_5
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 436092289905 0 5 2 3 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 151003299082305 0 6 7 1 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 169327061251105 0 1 3 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 111052698760225 0 1 3 2 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 4834681430800 1 3 2 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
            · exact Or.inr (fast10 64361250300160 2 3 11 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10))
          · exact Or.inr (fast10 93047909524240 1 3 2 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_1 G b1_9))
        · exact Or.inr (fast10 169614824055040 2 3 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
      · exact Or.inr (fast10 6004541043745 0 1 3 2 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
  · rcases e24 G with r2_8|b2_8
    · rcases e27 G with r2_11|b2_11
      · rcases e14 G with r1_6|b1_6
        · rcases e31 G with r3_7|b3_7
          · rcases e33 G with r3_9|b3_9
            · rcases e13 G with r1_5|b1_5
              · rcases e26 G with r2_10|b2_10
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 158773180127265 0 1 6 7 3 9 8 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_0 G r0_11))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 436092498960 1 5 4 2 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_1 G r1_6))
                    · exact Or.inr (fast10 186332867802145 0 1 3 2 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e53 G with r7_9|b7_9
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 516808534305 0 1 5 6 7 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                    · exact Or.inr (fast10 111052697777185 0 1 3 2 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 6006663427105 0 1 3 2 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
              · exact Or.inr (fast10 130041027100705 0 1 5 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
            · exact Or.inr (fast10 130041023967265 0 1 3 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
          · exact Or.inr (fast10 95138904420385 0 1 3 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 95138954739745 0 1 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 95137830679585 0 1 3 2 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 129766146061345 0 1 3 2 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))

theorem b910_396 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (r7_11 : G.red 7 11) (r1_4 : G.red 1 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · exact Or.inl (fast9 148805857247265 0 1 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
  · rcases e7 G with r0_9|b0_9
    · exact Or.inl (fast9 113903942172705 0 1 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
    · rcases e14 G with r1_6|b1_6
      · exact Or.inl (fast9 130041026576400 1 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
      · rcases e32 G with r3_8|b3_8
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 113285466918945 0 1 4 6 7 11 10 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_0 G r0_3))
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 158619707777280 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
            · rcases e40 G with r4_10|b4_10
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 148724254122240 2 3 8 9 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                · rcases e46 G with r5_10|b5_10
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 130032438616320 2 3 8 9 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 111069868143120 1 2 3 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_1 G r1_4))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 150849825607680 3 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e52 G with r7_8|b7_8
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 123516972367905 0 1 4 5 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 131968584056865 0 1 4 6 7 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 95147542056960 3 4 6 7 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_3 G r3_8))
                                  · exact Or.inr (fast10 113250832844065 0 1 6 7 2 11 10 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_5 G) (b5_0 G b0_5))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 158628295368720 1 4 5 9 8 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) r7_11 (r11_1 G r1_11))
                                · exact Or.inr (fast10 76594416739105 0 1 2 11 10 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 57902719063585 0 1 11 10 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 149161043322145 0 1 6 7 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 132256625725440 3 4 5 9 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e39 G with r4_9|b4_9
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 129766149792000 2 3 4 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                            · rcases e38 G with r4_8|b4_8
                              · rcases e57 G with r8_11|b8_11
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 129766145605665 0 1 4 3 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 113903942181120 2 3 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                    · rcases e2 G with r0_4|b0_4
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 105576604975905 0 1 2 3 8 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                        · rcases e13 G with r1_5|b1_5
                                          · exact Or.inl (fast9 111069871276065 0 1 5 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                          · rcases e35 G with r3_11|b3_11
                                            · rcases e48 G with r6_8|b6_8
                                              · rcases e21 G with r2_5|b2_5
                                                · exact Or.inl (fast9 106134355779840 2 3 4 6 7 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                                                · rcases e26 G with r2_10|b2_10
                                                  · exact Or.inl (fast9 150656551952640 2 3 4 5 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                                                  · rcases e15 G with r1_7|b1_7
                                                    · exact Or.inl (fast9 131963743199265 0 1 7 6 8 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                                    · rcases e6 G with r0_8|b0_8
                                                      · rcases e11 G with r1_3|b1_3
                                                        · exact Or.inl (fast9 131981744812065 0 1 3 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                        · rcases e58 G with r9_10|b9_10
                                                          · exact Or.inl (fast9 130124628590625 0 1 4 5 9 10 11 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_0 G r0_8))
                                                          · rcases e20 G with r2_4|b2_4
                                                            · exact Or.inl (fast9 105593784456225 0 1 4 2 3 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                                                            · exact Or.inr (fast10 8249179190305 0 1 3 2 4 5 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                                      · exact Or.inr (fast10 93022418109985 0 1 5 10 11 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 93086842619425 0 1 5 10 11 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 93048473151265 0 1 5 10 11 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                      · rcases e35 G with r3_11|b3_11
                                        · rcases e48 G with r6_8|b6_8
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 106134355779840 2 3 4 6 7 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                                            · rcases e31 G with r3_7|b3_7
                                              · exact Or.inl (fast9 167568741765120 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                                              · exact Or.inr (fast10 131942529521185 0 1 6 7 3 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 132302233011745 0 1 6 8 9 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 131942529525025 0 1 6 7 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 113285476327680 2 3 4 6 7 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_2 G r2_5))
                                  · exact Or.inr (fast10 149161049589025 0 1 6 7 2 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 95283907658785 0 1 6 2 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 113938025481505 0 1 6 7 2 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_0 G b0_9))
                        · exact Or.inr (fast10 113976679597345 0 1 6 7 2 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 113250830755105 0 1 6 7 2 11 10 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 95138954215440 1 4 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                · exact Or.inr (fast10 75869145408385 0 3 2 11 10 4 5 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e13 G with r1_5|b1_5
          · exact Or.inl (fast9 95138954215440 1 4 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
          · rcases e20 G with r2_4|b2_4
            · rcases e27 G with r2_11|b2_11
              · rcases e39 G with r4_9|b4_9
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 167569021804800 2 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 161991251861760 2 3 10 8 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 167568204898560 2 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 123516972367905 0 1 4 5 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 160818731024640 2 10 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e19 G with r1_11|b1_11
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 123514673928225 0 1 4 5 9 8 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e52 G with r7_8|b7_8
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 158774209028880 1 3 2 4 5 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_1 G r1_11))
                                      · rcases e29 G with r3_5|b3_5
                                        · exact Or.inl (fast9 167568154444560 1 4 2 3 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                                        · rcases e50 G with r6_10|b6_10
                                          · exact Or.inl (fast9 167423851495440 1 4 5 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
                                          · rcases e38 G with r4_8|b4_8
                                            · rcases e43 G with r5_7|b5_7
                                              · exact Or.inl (fast9 167569278500880 1 4 6 7 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                                              · exact Or.inr (fast10 7324080047905 0 1 5 7 6 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 8820406642465 0 1 5 4 8 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                    · rcases e59 G with r9_11|b9_11
                                      · rcases e46 G with r5_10|b5_10
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 163161515915280 1 4 5 10 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_1 G r1_11))
                                          · rcases e9 G with r0_11|b0_11
                                            · rcases e11 G with r1_3|b1_3
                                              · exact Or.inl (fast9 158845077107745 0 1 3 2 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                              · rcases e51 G with r6_11|b6_11
                                                · rcases e15 G with r1_7|b1_7
                                                  · exact Or.inl (fast9 158845949509665 0 1 7 6 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                                  · rcases e37 G with r4_7|b4_7
                                                    · rcases e6 G with r0_8|b0_8
                                                      · exact Or.inl (fast9 95146418045985 0 1 4 2 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                                                      · rcases e42 G with r5_6|b5_6
                                                        · exact Or.inl (fast9 167568221601825 0 1 4 6 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_5 G r5_6) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                                        · rcases e47 G with r5_11|b5_11
                                                          · rcases e40 G with r4_10|b4_10
                                                            · rcases e8 G with r0_10|b0_10
                                                              · exact Or.inl (fast9 115965526474785 0 1 4 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_0 G r0_10))
                                                              · exact Or.inr (fast10 11503334885665 0 1 5 6 7 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_0 G b0_10))
                                                            · exact Or.inr (fast10 5543065695265 0 1 3 2 10 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                                                          · exact Or.inr (fast10 111096181568545 0 1 3 2 10 11 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                                                    · rcases e47 G with r5_11|b5_11
                                                      · rcases e48 G with r6_8|b6_8
                                                        · exact Or.inl (fast9 158701310902305 0 1 4 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                                        · exact Or.inr (fast10 581266872865 0 1 5 4 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                                      · exact Or.inr (fast10 111053265974305 0 1 3 2 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                                · exact Or.inr (fast10 111778788815905 0 1 3 2 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 186252380895265 0 1 6 7 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 5126164079905 0 1 5 10 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 130333517301025 0 1 6 3 2 10 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                · exact Or.inr (fast10 95284436698945 0 7 6 1 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 94560838780705 0 1 5 4 11 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 167568741761280 2 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                          · exact Or.inr (fast10 149161043322145 0 1 6 7 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 149161331679265 0 1 5 6 7 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 363620348545 0 2 3 8 9 4 5 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e54 G with r7_10|b7_10
                · rcases e18 G with r1_10|b1_10
                  · rcases e39 G with r4_9|b4_9
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 6005497340160 2 3 6 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 3659318925345 0 1 10 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 3888110764065 0 1 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e43 G with r5_7|b5_7
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 8068251451425 0 1 4 5 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 7178309271585 0 1 4 6 7 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 165507911319585 0 1 4 5 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                                    · rcases e52 G with r7_8|b7_8
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 3661332291840 2 3 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                                        · rcases e49 G with r6_9|b6_9
                                          · rcases e10 G with r1_2|b1_2
                                            · exact Or.inl (fast9 10412447957520 1 2 4 5 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                                            · rcases e2 G with r0_4|b0_4
                                              · exact Or.inl (fast9 3798202908705 0 1 10 8 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                              · rcases e23 G with r2_7|b2_7
                                                · rcases e11 G with r1_3|b1_3
                                                  · exact Or.inl (fast9 10310191948560 1 3 2 4 5 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_1 G r1_10))
                                                  · rcases e35 G with r3_11|b3_11
                                                    · exact Or.inl (fast9 150840660882960 1 4 9 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
                                                    · rcases e44 G with r5_8|b5_8
                                                      · exact Or.inl (fast9 151132755329040 1 4 5 8 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_1 G r1_10))
                                                      · rcases e51 G with r6_11|b6_11
                                                        · exact Or.inl (fast9 115965277896720 1 4 5 7 6 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_1 G r1_10))
                                                        · exact Or.inr (fast10 148436908401985 0 4 5 1 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 113976671241505 0 1 6 7 2 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 151068016246800 1 4 6 7 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_1 G r1_10))
                                            · exact Or.inr (fast10 70951403283745 0 1 5 11 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                      · rcases e40 G with r4_10|b4_10
                                        · rcases e34 G with r3_10|b3_10
                                          · exact Or.inl (fast9 3661332291840 2 3 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                                          · rcases e25 G with r2_9|b2_9
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 113903879266560 2 3 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                              · exact Or.inr (fast10 728119915105 0 2 3 4 5 1 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 186252380899105 0 1 6 7 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 111053513197345 0 1 5 4 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                  · rcases e40 G with r4_10|b4_10
                                    · rcases e31 G with r3_7|b3_7
                                      · exact Or.inl (fast9 76373922750720 2 3 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                                      · rcases e38 G with r4_8|b4_8
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 150922840899600 1 4 8 9 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                                          · exact Or.inr (fast10 141400325777185 0 1 5 6 7 3 2 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 123579265226785 0 1 5 4 8 9 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_0 G b0_6))
                                    · exact Or.inr (fast10 111053513197345 0 1 5 4 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 115747090202640 1 4 5 9 8 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_1 G r1_10))
                                · exact Or.inr (fast10 129786482563105 0 1 5 7 6 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 141464498628385 0 1 5 7 6 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 363620348545 0 2 3 8 9 4 5 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 111777111115585 0 7 6 1 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 111777647986465 0 1 6 7 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 726442346305 0 7 6 1 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_397 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (r7_11 : G.red 7 11) (b1_4 : G.blue 1 4) (r3_7 : G.red 3 7) (b2_10 : G.blue 2 10) (b2_4 : G.blue 2 4) (b3_11 : G.blue 3 11) (r5_8 : G.red 5 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · exact Or.inl (fast9 167156711235840 2 3 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11))
  · rcases e30 G with r3_6|b3_6
    · exact Or.inl (fast9 148805890805760 3 6 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7))
    · rcases e5 G with r0_7|b0_7
      · rcases e17 G with r1_9|b1_9
        · rcases e43 G with r5_7|b5_7
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 158555283259425 0 1 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 5723453325345 0 1 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 74295795974160 1 8 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_1 G r1_9))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 148668419407905 0 1 9 4 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · exact Or.inr (fast10 183906211305505 0 1 8 9 4 5 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 150634540268065 0 1 4 5 7 6 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
        · rcases e46 G with r5_10|b5_10
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 8350295466240 2 3 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
            · rcases e6 G with r0_8|b0_8
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 53366134013985 0 1 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 3661869023265 0 1 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 131981716488225 0 1 6 4 5 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 40106410785 0 1 2 3 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 589575893025 0 1 3 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 589039023105 0 7 3 2 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e7 G with r0_9|b0_9
                                    · exact Or.inl (fast9 113903944269825 0 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 148473603498240 2 3 7 6 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8))
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 94783890980865 0 5 9 8 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
                                        · rcases e13 G with r1_5|b1_5
                                          · exact Or.inl (fast9 131981747945505 0 1 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 111776527317025 0 1 5 4 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 132392959606785 0 7 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                    · rcases e38 G with r4_8|b4_8
                                      · rcases e37 G with r4_7|b4_7
                                        · rcases e15 G with r1_7|b1_7
                                          · exact Or.inl (fast9 148473603489825 0 1 7 6 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 113250581174305 0 1 7 6 3 11 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 92361252758305 0 1 2 10 11 3 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 111566081569825 0 1 3 2 10 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 57763675111425 0 7 11 10 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e42 G with r5_6|b5_6
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 95147542052865 0 4 6 7 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 74101188888865 0 1 10 11 8 9 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_0 G b0_4))
                                    · exact Or.inr (fast10 141179958303265 0 1 4 5 6 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 141181027850785 0 1 4 7 6 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 150857874176545 0 1 9 8 7 6 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                    · exact Or.inr (fast10 150634540268065 0 1 4 5 7 6 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
              · rcases e29 G with r3_5|b3_5
                · rcases e15 G with r1_7|b1_7
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167568959619105 0 1 7 3 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 7724906595105 0 1 2 3 5 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57177112215585 0 1 11 10 6 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 6005245673505 0 1 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 148870346772480 3 5 4 6 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7))
                                  · rcases e43 G with r5_7|b5_7
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 148462342766625 0 1 5 4 6 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 132602823730465 0 1 5 4 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 92361251775265 0 1 2 10 11 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                              · rcases e43 G with r5_7|b5_7
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 113903343255585 0 1 7 3 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e40 G with r4_10|b4_10
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 131981747953920 2 3 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                          · rcases e16 G with r1_8|b1_8
                                            · exact Or.inl (fast9 148449475756065 0 1 8 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                            · rcases e3 G with r0_5|b0_5
                                              · exact Or.inl (fast9 7177772531745 0 1 7 6 4 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                              · rcases e18 G with r1_10|b1_10
                                                · exact Or.inl (fast9 3880845115425 0 1 10 6 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                · exact Or.inr (fast10 111776526202945 0 5 4 1 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 93084960650785 0 1 4 10 11 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 94601105082145 0 1 4 5 11 10 2 3 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 b6_8 (b8_0 G b0_8))
                                  · exact Or.inr (fast10 113294946030625 0 1 4 2 3 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 662872225825 0 1 4 5 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 93022666646305 0 1 2 10 11 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e52 G with r7_8|b7_8
                          · rcases e38 G with r4_8|b4_8
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 57202930286625 0 1 11 10 5 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 28325659425 0 1 2 3 5 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 9239356833825 0 1 7 6 4 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 148805922263040 3 5 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7))
                                      · exact Or.inr (fast10 113911257060385 0 1 4 2 3 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 57836114044705 0 1 11 10 6 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 186178376791585 0 1 4 8 9 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 113295197688865 0 1 4 2 3 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 662872225825 0 1 4 5 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 113911995062305 0 1 7 6 3 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 113911127037985 0 1 4 5 3 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e6 G with r0_8|b0_8
            · rcases e15 G with r1_7|b1_7
              · rcases e32 G with r3_8|b3_8
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 39569540385 0 1 7 3 2 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 74295795974145 0 8 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e57 G with r8_11|b8_11
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 3661869023265 0 1 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 39533774625 0 1 7 6 4 5 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_0 G r0_8))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 53366134013985 0 1 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e48 G with r6_8|b6_8
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 40106410785 0 1 2 3 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
                                      · rcases e38 G with r4_8|b4_8
                                        · rcases e8 G with r0_10|b0_10
                                          · exact Or.inl (fast9 150664036810785 0 1 7 6 4 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e24 G with r2_8|b2_8
                                            · rcases e13 G with r1_5|b1_5
                                              · exact Or.inl (fast9 40352643105 0 1 5 4 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_0 G r0_8))
                                              · rcases e37 G with r4_7|b4_7
                                                · rcases e11 G with r1_3|b1_3
                                                  · exact Or.inl (fast9 573654316065 0 1 3 2 8 4 5 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                                  · rcases e34 G with r3_10|b3_10
                                                    · exact Or.inl (fast9 74257039499520 2 3 10 11 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8))
                                                    · rcases e9 G with r0_11|b0_11
                                                      · exact Or.inl (fast9 167568959864865 0 1 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                                      · rcases e43 G with r5_7|b5_7
                                                        · rcases e54 G with r7_10|b7_10
                                                          · rcases e16 G with r1_8|b1_8
                                                            · rcases e25 G with r2_9|b2_9
                                                              · exact Or.inl (fast9 451784754465 0 1 7 3 2 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                                                              · rcases e23 G with r2_7|b2_7
                                                                · rcases e1 G with r0_3|b0_3
                                                                  · exact Or.inl (fast9 443192481825 0 1 7 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                                                  · rcases e3 G with r0_5|b0_5
                                                                    · exact Or.inl (fast9 26702533665 0 1 7 2 3 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                                                    · rcases e29 G with r3_5|b3_5
                                                                      · exact Or.inl (fast9 39601001505 0 1 7 2 3 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_0 G r0_8))
                                                                      · rcases e51 G with r6_11|b6_11
                                                                        · exact Or.inl (fast9 131980960530465 0 1 7 5 4 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                        · exact Or.inr (fast10 111737991039265 0 1 4 5 10 11 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_0 G b0_9))
                                                                · exact Or.inr (fast10 185818883241505 0 1 3 6 7 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                                            · exact Or.inr (fast10 76592158552705 0 2 3 11 10 5 4 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_1 G b1_4) b1_8 (b8_9 G) (b9_0 G b0_9))
                                                          · exact Or.inr (fast10 185819734435105 0 1 4 5 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                        · exact Or.inr (fast10 185819198685985 0 1 2 4 5 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 169326523286305 0 1 2 5 4 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 111776528300065 0 1 4 5 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 95283857343265 0 1 2 3 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 6187307464225 0 1 4 5 10 2 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 6223546250785 0 1 4 5 10 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 6225676928545 0 1 4 5 10 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 146960900388385 0 1 4 5 10 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 111738024593185 0 1 4 5 10 11 2 3 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 b6_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 113473044961825 0 1 9 8 3 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
              · exact Or.inr (fast10 113250579077665 0 1 7 6 3 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
            · exact Or.inr (fast10 76527734043265 0 2 3 11 10 5 4 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_1 G b1_4) b1_9 (b9_8 G) (b8_0 G b0_8))
      · rcases e13 G with r1_5|b1_5
        · rcases e58 G with r9_10|b9_10
          · rcases e21 G with r2_5|b2_5
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 131981663818785 0 1 5 2 3 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e59 G with r9_11|b9_11
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 115965528571920 1 5 4 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_1 G r1_10))
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 113628536643840 2 3 7 6 9 11 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_2 G r2_5))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 76309499224320 2 3 7 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                      · exact Or.inr (fast10 74249935389985 0 1 10 11 2 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 75893004837120 2 3 7 11 10 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                  · exact Or.inr (fast10 106071347909665 0 1 4 2 3 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 129745211852065 0 1 4 5 2 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 131981747945505 0 1 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
            · rcases e21 G with r2_5|b2_5
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 76373923733760 2 3 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                · exact Or.inr (fast10 111328387893025 0 1 4 9 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 132602824713505 0 1 4 5 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 129745210869025 0 1 5 4 2 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_398 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (r7_11 : G.red 7 11) (b1_4 : G.blue 1 4) (r3_7 : G.red 3 7) (b2_10 : G.blue 2 10) (b2_4 : G.blue 2 4) (b3_11 : G.blue 3 11) (b5_8 : G.blue 5 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e33 G with r3_9|b3_9
  · rcases e58 G with r9_10|b9_10
    · rcases e51 G with r6_11|b6_11
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 95138702434560 2 3 7 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 9316663107840 2 3 7 6 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8))
          · rcases e7 G with r0_9|b0_9
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 619926995745 0 1 2 3 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
              · rcases e54 G with r7_10|b7_10
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 8351114330145 0 1 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 92978366840865 0 1 7 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 10446525837345 0 1 3 7 6 4 5 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_0 G r0_10))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 150922583887905 0 1 8 9 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 63187632586785 0 1 11 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 148805890805760 3 6 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7))
                                · rcases e41 G with r4_11|b4_11
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 80780338724865 0 7 6 11 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 129745211852065 0 1 4 5 2 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 129785918932240 1 7 6 3 2 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_1 G b1_8))
                            · exact Or.inr (fast10 131961413854480 1 4 5 8 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 148805890805760 3 6 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 113903125401600 3 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9))
                          · exact Or.inr (fast10 169325671962145 0 1 7 6 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e14 G with r1_6|b1_6
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 148848858365985 0 1 6 4 5 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                    · exact Or.inr (fast10 150657256617505 0 1 4 5 8 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                  · exact Or.inr (fast10 131961162196240 1 4 5 8 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
            · rcases e18 G with r1_10|b1_10
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 10411879768080 1 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                · exact Or.inr (fast10 76592160650785 0 1 3 11 10 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 74393137403425 0 1 10 11 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e7 G with r0_9|b0_9
        · rcases e52 G with r7_8|b7_8
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 619926995745 0 1 2 3 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
            · rcases e13 G with r1_5|b1_5
              · exact Or.inl (fast9 9446330990625 0 1 5 4 6 7 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
              · rcases e53 G with r7_9|b7_9
                · rcases e5 G with r0_7|b0_7
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 4627417800960 2 3 9 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 3935641731105 0 1 10 8 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 167607682801920 2 3 7 6 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e17 G with r1_9|b1_9
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 4627417792545 0 1 9 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · rcases e37 G with r4_7|b4_7
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 57816174231585 0 1 11 10 8 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 111276436488225 0 1 9 8 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_0 G r0_7))
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 148668413920545 0 1 9 3 2 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 111276043272225 0 1 9 8 10 11 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) r4_6 (r6_0 G r0_6))
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 74295795978240 3 8 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_3 G r3_9))
                                          · exact Or.inr (fast10 167147414447905 0 1 4 5 8 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                · exact Or.inr (fast10 108853927171105 0 1 10 2 3 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 148805890801665 0 6 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                              · exact Or.inr (fast10 158553186141985 0 1 9 8 5 4 2 3 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_0 G b0_6))
                        · exact Or.inr (fast10 141171401923105 0 1 4 5 8 9 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 9316663107840 2 3 7 6 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8))
                    · exact Or.inr (fast10 140761802962465 0 1 4 5 8 2 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 141099996846625 0 1 5 8 9 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 140760695675425 0 1 4 5 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · rcases e18 G with r1_10|b1_10
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 3661869023265 0 1 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
            · exact Or.inr (fast10 71095189722625 0 7 6 11 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 74393137403425 0 1 10 11 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 148867865877025 0 1 4 5 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 151066889124385 0 1 4 5 8 9 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))

theorem b910_399 (_b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (r7_11 : G.red 7 11) (b1_4 : G.blue 1 4) (b3_7 : G.blue 3 7) (r5_8 : G.red 5 8) (r1_9 : G.red 1 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · exact Or.inl (fast9 150841235669025 0 1 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
  · rcases e4 G with r0_6|b0_6
    · exact Or.inl (fast9 129972308017185 0 1 9 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
    · rcases e27 G with r2_11|b2_11
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 129970009577505 0 1 9 5 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_8 r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 70988671165200 1 3 2 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_1 G r1_9))
          · rcases e47 G with r5_11|b5_11
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 105778473664545 0 1 9 8 5 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 158555283267840 2 3 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                · rcases e21 G with r2_5|b2_5
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 167568204898560 2 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 88186825408545 0 1 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 161647659720960 2 3 10 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 158837898420480 2 3 4 6 7 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_2 G r2_11))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 167294969053200 1 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 167633985143040 2 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
                                  · rcases e43 G with r5_7|b5_7
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 167568741761280 2 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                                      · rcases e42 G with r5_6|b5_6
                                        · rcases e29 G with r3_5|b3_5
                                          · exact Or.inl (fast9 167157530108160 2 3 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_2 G r2_11))
                                          · exact Or.inr (fast10 169325636310145 0 6 7 2 3 5 4 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) (b4_1 G b1_4) b1_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 11615290492705 0 1 4 5 6 7 2 3 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 b9_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 57520794591265 0 1 11 10 9 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 113903944270080 2 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                              · rcases e42 G with r5_6|b5_6
                                · rcases e29 G with r3_5|b3_5
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 158628295614720 2 3 5 9 8 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                                    · rcases e54 G with r7_10|b7_10
                                      · exact Or.inl (fast9 166062313447680 2 3 5 4 6 7 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) r8_11 (r11_2 G r2_11))
                                      · exact Or.inr (fast10 11358443894305 0 1 4 8 9 2 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                  · exact Or.inr (fast10 517984179745 0 1 4 5 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 371390559265 0 1 3 2 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 167569560633600 2 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 95138954215680 2 4 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                            · exact Or.inr (fast10 169841797583905 0 1 4 2 3 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 132311846367265 0 1 3 7 9 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 167294969053200 1 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_1 G r1_11))
                      · exact Or.inr (fast10 169325636306305 0 6 7 3 2 5 4 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_1 G b1_4) b1_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 517984183585 0 1 4 5 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · rcases e23 G with r2_7|b2_7
              · exact Or.inl (fast9 167568741761280 2 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
              · exact Or.inr (fast10 169325638407265 0 6 7 2 3 1 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e46 G with r5_10|b5_10
        · rcases e42 G with r5_6|b5_6
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 158555283259425 0 1 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 111258850885665 0 1 9 5 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
              · rcases e38 G with r4_8|b4_8
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 148668418424865 0 1 9 5 4 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 76519982956560 1 6 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 111276035416320 2 3 9 8 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 223446669345 0 1 9 8 4 6 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 74295795974160 1 8 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_1 G r1_9))
                                · exact Or.inr (fast10 169759169607745 0 7 6 1 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169759706478625 0 1 6 7 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 150858413445120 3 5 9 8 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10))
                          · exact Or.inr (fast10 113252285777185 0 1 4 5 2 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 76519982956560 1 6 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                      · exact Or.inr (fast10 169325384529985 0 7 6 1 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e25 G with r2_9|b2_9
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 113903945130240 2 3 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e15 G with r1_7|b1_7
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 149078907551760 1 7 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                          · exact Or.inr (fast10 105916477441825 0 1 4 8 9 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 169325636188225 0 6 7 1 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 111341021071105 0 4 8 9 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e29 G with r3_5|b3_5
                      · rcases e54 G with r7_10|b7_10
                        · rcases e51 G with r6_11|b6_11
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 148462311309345 0 1 6 4 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e58 G with r9_10|b9_10
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 6005496778785 0 1 6 7 10 8 9 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_0 G r0_3))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 9416552559120 1 2 3 5 4 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_1 G r1_9))
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 8351114338320 1 3 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 95138954084385 0 1 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 150785401094160 1 9 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                                        · exact Or.inr (fast10 111053260425025 0 5 4 1 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 130105833920545 0 1 4 8 9 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 176284936402465 0 1 4 8 9 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 186180390057505 0 1 4 8 9 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 148805890801680 1 6 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                        · exact Or.inr (fast10 169325636188225 0 6 7 1 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 111276035407905 0 1 9 8 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                      · exact Or.inr (fast10 516531246625 0 1 6 7 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 169326489597985 0 1 4 5 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 111053262522145 0 1 4 5 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_400 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (r7_11 : G.red 7 11) (b1_4 : G.blue 1 4) (b3_7 : G.blue 3 7) (r5_8 : G.red 5 8) (b1_9 : G.blue 1 9) (r5_6 : G.red 5 6) (r3_10 : G.red 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · exact Or.inl (fast9 74287206048000 2 3 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
  · rcases e24 G with r2_8|b2_8
    · exact Or.inl (fast9 73707385463040 2 3 10 11 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_2 G r2_8))
    · rcases e51 G with r6_11|b6_11
      · rcases e27 G with r2_11|b2_11
        · exact Or.inl (fast9 161647659720960 2 3 10 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 3661869031680 2 3 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
          · rcases e4 G with r0_6|b0_6
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 5523486819105 0 1 2 3 10 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 4831997079585 0 1 3 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                · rcases e7 G with r0_9|b0_9
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 95207420854305 0 1 7 6 11 10 8 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) r5_9 (r9_0 G r0_9))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 74320205717505 0 3 10 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 8349454394625 0 6 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 76511395119105 0 6 7 11 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 74320205709345 0 1 10 11 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 113903912812545 0 6 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                  · exact Or.inr (fast10 169476730681360 1 9 8 4 5 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                                · exact Or.inr (fast10 509360841505 0 1 2 5 4 8 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                            · exact Or.inr (fast10 113252252230945 0 1 4 5 2 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e43 G with r5_7|b5_7
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 3661332291840 2 3 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 132230924992545 0 1 8 9 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 148804397432865 0 1 7 5 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 95139048587265 0 4 5 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                · rcases e29 G with r3_5|b3_5
                                  · rcases e57 G with r8_11|b8_11
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 133076964614400 2 3 5 4 6 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 95139048464640 2 3 5 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 151004408647680 3 5 4 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_3 G r3_10))
                                          · rcases e47 G with r5_11|b5_11
                                            · rcases e46 G with r5_10|b5_10
                                              · rcases e41 G with r4_11|b4_11
                                                · exact Or.inl (fast9 80781190041600 3 5 4 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_3 G r3_10))
                                                · exact Or.inr (fast10 76594299500065 0 1 4 11 10 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 131942563067425 0 1 3 7 6 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 148435237484065 0 1 3 7 6 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                    · rcases e46 G with r5_10|b5_10
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 74184127422720 2 3 10 11 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 74248599109665 0 1 10 11 7 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                          · exact Or.inr (fast10 149159922521185 0 4 5 2 3 1 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 149159925855265 0 1 3 2 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 74248599118080 2 3 10 11 7 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                                    · exact Or.inr (fast10 727581939745 0 1 4 5 3 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_0 G b0_9))
                            · rcases e9 G with r0_11|b0_11
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 161647659712545 0 1 10 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 167568993419265 0 6 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e46 G with r5_10|b5_10
                                      · rcases e13 G with r1_5|b1_5
                                        · exact Or.inl (fast9 165225364979745 0 1 5 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 169768332232720 1 5 4 7 6 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) b2_11 (b11_10 G) (b10_1 G b1_10))
                                      · exact Or.inr (fast10 76555802313505 0 1 2 11 10 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 88650430231585 0 1 3 2 11 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 126463321178145 0 1 10 8 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 176211318372385 0 1 8 9 6 7 3 2 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186261004366465 0 2 3 7 6 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8) b1_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 111740172044065 0 1 4 5 10 11 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e58 G with r9_10|b9_10
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 108883134193920 2 3 10 6 7 11 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 63252057096225 0 1 11 6 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 80698987249665 0 6 7 11 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 57902339786785 0 1 11 10 4 5 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_7 (b7_2 G b2_7) b2_8 (b8_9 G) (b9_0 G b0_9))
                              · rcases e41 G with r4_11|b4_11
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 80845014896640 3 6 7 11 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_3 G r3_10))
                                  · exact Or.inr (fast10 727265523745 0 1 3 6 7 5 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 169532567606305 0 1 9 2 3 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 151321634367265 0 1 4 5 7 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                        · exact Or.inr (fast10 141464684422945 0 1 4 5 7 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 130469379192865 0 1 3 7 6 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e29 G with r3_5|b3_5
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 150858413445120 3 5 9 8 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10))
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 115965528576000 3 5 4 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_3 G r3_10))
                  · exact Or.inr (fast10 105916477441825 0 1 4 8 9 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 150849825607680 3 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10))
                · exact Or.inr (fast10 509394245665 0 1 4 5 3 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_0 G b0_6))
      · rcases e8 G with r0_10|b0_10
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 150647962140705 0 1 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e58 G with r9_10|b9_10
            · rcases e47 G with r5_11|b5_11
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 3661869031680 2 3 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                · rcases e46 G with r5_10|b5_10
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 10476304269345 0 1 7 6 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                    · rcases e29 G with r3_5|b3_5
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 130105450963200 2 3 5 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 111069871284480 2 3 5 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 150635077976865 0 1 2 3 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 98437485821985 0 1 6 7 11 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 115450132530945 0 5 4 6 7 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_0 G r0_10))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 150858413441025 0 5 9 8 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 161630479859745 0 1 10 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 176284936402465 0 1 4 8 9 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                                      · exact Or.inr (fast10 169614566909200 1 4 8 9 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 95138954219520 3 4 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5))
                              · exact Or.inr (fast10 289753629985 0 1 8 9 2 6 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) (b5_0 G b0_5))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e40 G with r4_10|b4_10
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 126471910990080 2 3 10 4 5 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_8 r8_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 116029954064385 0 4 5 6 7 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 289752646945 0 1 8 9 2 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 94558881290785 0 1 7 6 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 141465069176080 1 4 5 3 2 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (fast10 111052943759905 0 1 4 5 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 71096291457040 1 4 5 11 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
            · exact Or.inr (fast10 111340702177825 0 1 8 9 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 169550142268705 0 1 9 8 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_401 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (r7_11 : G.red 7 11) (b1_4 : G.blue 1 4) (b3_7 : G.blue 3 7) (r5_8 : G.red 5 8) (b1_9 : G.blue 1 9) (r5_6 : G.red 5 6) (b3_10 : G.blue 3 10) (r8_11 : G.red 8 11) (r2_10 : G.red 2 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · exact Or.inl (fast9 133076965597440 2 3 4 5 6 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_2 G r2_10))
  · rcases e33 G with r3_9|b3_9
    · exact Or.inl (fast9 150841235677440 2 3 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
    · rcases e30 G with r3_6|b3_6
      · exact Or.inl (fast9 151075530481920 2 3 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
      · rcases e52 G with r7_8|b7_8
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 150664855691520 2 3 5 4 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_2 G r2_10))
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 150849825603840 2 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
            · rcases e9 G with r0_11|b0_11
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 167156711227425 0 1 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 167294969053185 0 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 160818731024640 2 10 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                      · exact Or.inr (fast10 130468225964065 0 1 4 5 3 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 727294638145 0 5 4 1 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e21 G with r2_5|b2_5
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 151004408643840 2 5 4 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10))
                  · exact Or.inr (fast10 590142986785 0 1 4 5 3 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                · exact Or.inr (fast10 186324275660065 0 1 4 5 2 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e3 G with r0_5|b0_5
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 160818731024640 2 10 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
            · exact Or.inr (fast10 167350548593185 0 1 9 8 7 6 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · exact Or.inr (fast10 508226515585 0 2 3 6 7 8 9 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9) b1_4 (b4_5 G) (b5_0 G b0_5))

theorem b910_402 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (r7_11 : G.red 7 11) (b1_4 : G.blue 1 4) (b3_7 : G.blue 3 7) (r5_8 : G.red 5 8) (b1_9 : G.blue 1 9) (r5_6 : G.red 5 6) (b3_10 : G.blue 3 10) (r8_11 : G.red 8 11) (b2_10 : G.blue 2 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e15 G with r1_7|b1_7
    · exact Or.inl (fast9 167156711227425 0 1 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e18 G with r1_10|b1_10
      · exact Or.inl (fast9 161647659712545 0 1 10 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
      · rcases e38 G with r4_8|b4_8
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 167568204890145 0 1 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e32 G with r3_8|b3_8
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 158353414570785 0 1 2 3 8 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 158349125824545 0 1 3 8 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e59 G with r9_11|b9_11
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 92786735980800 2 3 8 10 11 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_2 G r2_7))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 141370833772800 2 3 8 4 5 6 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_2 G r2_9))
                      · rcases e3 G with r0_5|b0_5
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 158909564413185 0 5 4 6 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 158619708751905 0 1 8 9 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 95138954215425 0 4 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 167568151491585 0 5 3 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 167568219644160 2 3 5 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 132256624742400 3 5 4 9 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8))
                                          · exact Or.inr (fast10 167415224760865 0 1 8 9 6 7 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 289752646945 0 1 8 9 2 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 148435489153825 0 1 2 6 7 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                            · rcases e47 G with r5_11|b5_11
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 158619707768865 0 1 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 131955984441600 2 3 8 4 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 129757560971265 0 3 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 290319607585 0 1 8 9 4 5 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 290353153825 0 1 8 9 4 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 7259341476880 1 6 7 2 3 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8))
                              · exact Or.inr (fast10 94560302889505 0 1 4 5 11 10 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 88250430071040 2 3 8 9 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e48 G with r6_8|b6_8
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 158619707777280 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                                · exact Or.inr (fast10 129743507249185 0 1 6 7 3 10 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 507974858785 0 1 3 7 6 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 113250866378785 0 1 3 7 6 11 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 92373599658240 2 3 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e49 G with r6_9|b6_9
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 167432407875585 0 4 5 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 132376311142945 0 1 6 7 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 169876277842960 1 4 5 2 3 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_1 G b1_10))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 158619707768865 0 1 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 94845772920865 0 1 8 9 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 151141056789025 0 1 3 7 6 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
            · rcases e3 G with r0_5|b0_5
              · rcases e39 G with r4_9|b4_9
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 167569023893505 0 5 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 95138954215425 0 4 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                      · exact Or.inr (fast10 363052282465 0 2 3 8 9 1 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 516843346465 0 1 4 5 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · rcases e21 G with r2_5|b2_5
                  · rcases e51 G with r6_11|b6_11
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 158331944973345 0 1 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 140962816139520 2 3 9 8 4 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_2 G r2_5))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 94589198803200 2 3 6 7 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                            · rcases e52 G with r7_8|b7_8
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 158366018372385 0 1 2 5 4 6 7 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_11 (r11_0 G r0_11))
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 158366018380545 0 3 2 5 4 6 7 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_11 (r11_0 G r0_11))
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 167351087857665 0 5 9 8 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 167157530099745 0 1 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 9095031777040 1 5 4 9 8 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 158628295606305 0 1 5 9 8 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 371383900705 0 1 5 4 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 150993878006305 0 1 3 8 9 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                    · exact Or.inr (fast10 150858159381025 0 1 9 8 3 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                  · exact Or.inr (fast10 507940198945 0 1 6 7 3 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
              · rcases e20 G with r2_4|b2_4
                · rcases e49 G with r6_9|b6_9
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 158331945956385 0 1 3 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 158845176644385 0 1 2 4 5 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_6 r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 53293118726400 2 3 11 7 6 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e37 G with r4_7|b4_7
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 158845176652545 0 3 2 4 5 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_6 r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 111258850894080 2 3 9 5 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 132256625721600 2 4 5 9 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 167568993419265 0 6 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 129968294102305 0 1 9 8 2 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 363053265505 0 2 3 8 9 1 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 113903945253120 2 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                            · exact Or.inr (fast10 111703513856545 0 1 4 5 10 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · exact Or.inr (fast10 362768052865 0 2 3 8 9 6 7 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7) b1_4 (b4_5 G) (b5_0 G b0_5))
                · rcases e51 G with r6_11|b6_11
                  · rcases e53 G with r7_9|b7_9
                    · rcases e35 G with r3_11|b3_11
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 53430558531840 2 3 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
                        · exact Or.inr (fast10 507941312545 0 1 6 7 3 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 113250832832545 0 1 6 7 3 11 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 370502367265 0 1 6 7 9 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 94558883510305 0 1 7 6 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
        · rcases e29 G with r3_5|b3_5
          · rcases e49 G with r6_9|b6_9
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 158331944977185 0 1 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 158845175672865 0 1 3 5 4 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 123799835255040 2 3 5 4 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e3 G with r0_5|b0_5
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 158846515426305 0 5 3 2 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 167568204890145 0 1 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 158619707768865 0 1 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                              · rcases e41 G with r4_11|b4_11
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 148805922258945 0 5 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                  · rcases e43 G with r5_7|b5_7
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 148803507790080 2 3 5 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
                                      · rcases e51 G with r6_11|b6_11
                                        · rcases e59 G with r9_11|b9_11
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 158765733131265 0 5 3 2 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 167568235049985 0 5 3 2 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e19 G with r1_11|b1_11
                                                · exact Or.inl (fast9 62016199852065 0 1 11 7 6 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                                · rcases e7 G with r0_9|b0_9
                                                  · exact Or.inl (fast9 113903944269825 0 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                  · exact Or.inr (fast10 57902182193185 0 1 11 10 3 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 113613159503905 0 1 4 8 9 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_0 G b0_7))
                                        · exact Or.inr (fast10 148797682550305 0 1 4 8 9 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 3743610848545 0 1 10 3 2 9 8 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_0 G b0_7))
                                · exact Or.inr (fast10 130469060957200 1 6 7 2 3 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 7323765986320 1 6 7 2 3 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 167568204890145 0 1 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 516531246625 0 1 6 7 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 93011818527265 0 1 3 10 11 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
            · rcases e13 G with r1_5|b1_5
              · rcases e40 G with r4_10|b4_10
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 167125871707425 0 1 5 3 2 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 146744271962145 0 1 5 4 10 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 146744271970560 2 3 5 4 10 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_7 G r7_11) (r7_2 G r2_7))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 133076964605985 0 1 5 4 6 7 11 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) r8_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 11357873477665 0 1 4 8 9 6 7 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 94560839759905 0 1 4 5 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 94848598308880 1 4 8 9 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
                · exact Or.inr (fast10 9166333123105 0 1 7 6 9 8 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 436060068385 0 1 5 4 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · rcases e22 G with r2_6|b2_6
            · rcases e51 G with r6_11|b6_11
              · rcases e59 G with r9_11|b9_11
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 158364125770785 0 1 3 2 6 4 5 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_11 (r11_0 G r0_11))
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 158909568721665 0 3 2 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 158909568713505 0 1 2 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e4 G with r0_6|b0_6
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 158909535175425 0 6 2 3 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 163162359332865 0 6 7 10 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 167561476112385 0 6 4 5 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 132238553819425 0 1 7 9 8 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 509394367105 0 2 3 5 4 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_0 G b0_6))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e7 G with r0_9|b0_9
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 149078370680865 0 1 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                              · exact Or.inr (fast10 5124742735120 1 6 7 10 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 5124709180705 0 1 7 10 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 9158850226465 0 1 4 8 9 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 74036655135265 0 1 10 11 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 150634825472545 0 1 4 5 3 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
            · exact Or.inr (fast10 225643428385 0 1 9 8 4 5 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
  · rcases e22 G with r2_6|b2_6
    · rcases e29 G with r3_5|b3_5
      · exact Or.inl (fast9 130041026453760 2 3 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
      · rcases e6 G with r0_8|b0_8
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 588502152225 0 1 3 2 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e38 G with r4_8|b4_8
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 73707385454625 0 1 10 11 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
              · rcases e37 G with r4_7|b4_7
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 123379533553920 2 3 9 5 4 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 53139640623360 2 3 11 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 74257073045760 2 6 10 11 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8))
                        · exact Or.inr (fast10 186259851139105 0 1 4 5 3 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 148805890801920 2 6 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                        · exact Or.inr (fast10 185819482773025 0 1 4 5 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e14 G with r1_6|b1_6
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 132392422735905 0 1 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 94589198794785 0 1 6 7 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 76074619336225 0 1 9 11 10 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 176576428060705 0 1 3 5 4 7 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 185818595817505 0 1 6 7 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186040810043425 0 1 9 8 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186032220108865 0 8 9 1 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e29 G with r3_5|b3_5
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 131981747953920 2 3 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
        · exact Or.inr (fast10 186042783139105 0 1 9 8 2 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 185819197560865 0 1 4 5 3 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_403 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (r7_11 : G.red 7 11) (b1_4 : G.blue 1 4) (b3_7 : G.blue 3 7) (r5_8 : G.red 5 8) (b1_9 : G.blue 1 9) (_r5_6 : G.red 5 6) (b3_10 : G.blue 3 10) (b8_11 : G.blue 8 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e3 G with r0_5|b0_5
    · rcases e50 G with r6_10|b6_10
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 7176983688225 0 1 3 2 6 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
        · rcases e33 G with r3_9|b3_9
          · exact Or.inl (fast9 129972308025600 2 3 9 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 59954615549985 0 1 11 7 6 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
            · rcases e21 G with r2_5|b2_5
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 59954615558400 2 3 11 7 6 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                · rcases e49 G with r6_9|b6_9
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 76382613798945 0 1 7 11 10 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 95139047604480 2 5 4 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e4 G with r0_6|b0_6
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 7177045877505 0 3 2 5 4 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 7177045869345 0 1 2 5 4 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 130041025593345 0 5 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 132311568128545 0 1 7 4 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 92868366578305 0 2 3 10 11 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 111631300598305 0 1 7 4 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 148805890801920 2 6 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                    · exact Or.inr (fast10 92868333025825 0 1 3 10 11 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 95138954215425 0 4 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · exact Or.inr (fast10 94781348411425 0 1 9 8 11 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 94783603251745 0 1 9 8 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 92865793962625 0 2 3 10 11 8 9 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9) b1_4 (b4_5 G) (b5_0 G b0_5))
  · exact Or.inr (fast10 94783636797985 0 1 9 8 11 10 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))

theorem b910_404 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (_r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (r7_11 : G.red 7 11) (b1_4 : G.blue 1 4) (b3_7 : G.blue 3 7) (r5_8 : G.red 5 8) (b1_9 : G.blue 1 9) (b5_6 : G.blue 5 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · rcases e27 G with r2_11|b2_11
    · rcases e33 G with r3_9|b3_9
      · exact Or.inl (fast9 158555283267840 2 3 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
      · rcases e52 G with r7_8|b7_8
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 73707385454625 0 1 10 11 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_0 G r0_8))
          · rcases e41 G with r4_11|b4_11
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 158774259360000 2 3 6 4 5 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_2 G r2_11))
              · rcases e24 G with r2_8|b2_8
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 88549348488225 0 1 3 2 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 158772111869985 0 1 6 4 5 9 8 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_0 G r0_11))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 158340534911745 0 8 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 158361437079585 0 1 5 4 6 7 8 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_2 G r2_8) r2_11 (r11_0 G r0_11))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 167342500020225 0 8 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e57 G with r8_11|b8_11
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 53366134022400 2 3 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8))
                                · exact Or.inr (fast10 148435768678945 0 1 4 5 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 111631619103265 0 1 6 7 10 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 185818629485185 0 2 3 7 6 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 590109440545 0 1 4 5 6 7 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
            · exact Or.inr (fast10 73669550643745 0 1 10 11 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 581519514145 0 1 4 5 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 150849825603585 0 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
      · exact Or.inr (fast10 169326489597985 0 1 4 5 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
  · exact Or.inr (fast10 662589354625 0 2 3 7 6 5 4 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_1 G b1_4) b1_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_405 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (r7_11 : G.red 7 11) (b1_4 : G.blue 1 4) (b3_7 : G.blue 3 7) (b5_8 : G.blue 5 8) (r6_9 : G.red 6 9) (r3_10 : G.red 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · exact Or.inl (fast9 74149767225600 2 3 10 11 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
  · rcases e51 G with r6_11|b6_11
    · rcases e23 G with r2_7|b2_7
      · exact Or.inl (fast9 3661869031680 2 3 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
      · rcases e7 G with r0_9|b0_9
        · rcases e10 G with r1_2|b1_2
          · exact Or.inl (fast9 111671162979105 0 1 2 3 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 92977561546785 0 1 3 10 11 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
            · rcases e4 G with r0_6|b0_6
              · rcases e21 G with r2_5|b2_5
                · exact Or.inl (fast9 8349454394625 0 6 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 113902619983905 0 1 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 76519976232705 0 6 7 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 160818731024385 0 10 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 167568204890145 0 1 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e59 G with r9_11|b9_11
                            · rcases e41 G with r4_11|b4_11
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 78718999487745 0 6 7 11 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 111687177273345 0 6 7 8 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                                  · exact Or.inr (fast10 169347880548385 0 1 4 5 8 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 169351692420385 0 1 6 7 2 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169904617894945 0 1 3 2 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e40 G with r4_10|b4_10
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 95177356541985 0 1 7 6 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 78718999487745 0 6 7 11 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 148721989189665 0 1 8 9 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                · rcases e48 G with r6_8|b6_8
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 61127132577825 0 1 11 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e33 G with r3_9|b3_9
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 76519976232705 0 6 7 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e14 G with r1_6|b1_6
                                          · exact Or.inl (fast9 95177608200225 0 1 6 7 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                                          · rcases e41 G with r4_11|b4_11
                                            · rcases e46 G with r5_10|b5_10
                                              · exact Or.inl (fast9 78719006081025 0 6 7 11 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                              · exact Or.inr (fast10 185818598037025 0 1 6 7 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 175953058289185 0 1 6 7 3 2 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 95177608200225 0 1 6 7 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 443514706465 0 1 6 7 3 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 175945319418145 0 1 4 5 8 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 186397292311585 0 1 3 2 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e14 G with r1_6|b1_6
                            · rcases e33 G with r3_9|b3_9
                              · rcases e42 G with r5_6|b5_6
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 70876951805985 0 1 6 11 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 8349471301665 0 1 6 5 4 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 7238143997985 0 1 6 7 8 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 186186840159265 0 1 3 2 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 185818915816225 0 1 2 3 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186186840163105 0 1 2 3 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 185818597053985 0 1 6 7 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185844584956705 0 1 2 3 7 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 185819482776865 0 1 4 5 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e33 G with r3_9|b3_9
                · rcases e54 G with r7_10|b7_10
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 8316754624545 0 1 5 4 6 7 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_3 G r3_10) r3_9 (r9_0 G r0_9))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 167333910094080 2 3 9 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 5722634461440 2 3 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 80416124375040 3 9 8 11 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10))
                            · exact Or.inr (fast10 111053262522145 0 1 4 5 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 105577179219745 0 1 4 5 8 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 74287206048000 2 3 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                      · exact Or.inr (fast10 436379813665 0 1 4 5 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 131943985656865 0 1 3 2 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 509395370785 0 1 2 4 5 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e14 G with r1_6|b1_6
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 4831997080080 1 2 3 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_1 G r1_6))
            · rcases e4 G with r0_6|b0_6
              · rcases e54 G with r7_10|b7_10
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 6005497331745 0 1 6 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 3888110772480 2 3 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8))
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 160818731028480 3 10 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_3 G r3_11))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e8 G with r0_10|b0_10
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 10340189601825 0 1 6 4 5 9 8 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_0 G r0_10))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 98373061312545 0 1 6 7 11 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 88688931596065 0 1 4 5 11 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 169475119089505 0 9 8 5 4 1 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_1 G b1_4) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 74393137403425 0 1 10 11 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e41 G with r4_11|b4_11
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167568204890145 0 1 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 185969940985345 0 9 8 5 4 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 111777606468385 0 1 2 7 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 726697198945 0 6 7 3 2 1 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_1 G b1_2) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 726982415905 0 1 6 7 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e18 G with r1_10|b1_10
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 74287206039585 0 1 10 11 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
        · rcases e14 G with r1_6|b1_6
          · rcases e57 G with r8_11|b8_11
            · rcases e46 G with r5_10|b5_10
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 167568204890145 0 1 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · exact Or.inr (fast10 176074487330305 0 9 8 5 4 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 111052943759905 0 1 4 5 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 141465066099745 0 1 4 2 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 726982415905 0 1 6 7 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e3 G with r0_5|b0_5
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 113903944269825 0 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e24 G with r2_8|b2_8
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 131981747953920 2 3 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
              · exact Or.inr (fast10 73668982569505 0 1 10 11 6 7 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
            · exact Or.inr (fast10 74394823063585 0 1 10 11 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 73668984666145 0 1 10 11 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))

theorem b910_406 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (r7_11 : G.red 7 11) (b1_4 : G.blue 1 4) (b3_7 : G.blue 3 7) (b5_8 : G.blue 5 8) (r6_9 : G.red 6 9) (b3_10 : G.blue 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e14 G with r1_6|b1_6
    · exact Or.inl (fast9 167568204890145 0 1 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e7 G with r0_9|b0_9
      · rcases e47 G with r5_11|b5_11
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 158619707768865 0 1 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
          · rcases e59 G with r9_11|b9_11
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 161989096046625 0 1 10 8 9 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
              · rcases e25 G with r2_9|b2_9
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 158673381307425 0 1 3 2 9 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 158606822867745 0 1 2 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 113903942181120 2 3 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 167294969053185 0 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e50 G with r6_10|b6_10
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 165507437494305 0 1 7 6 4 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 167568236347425 0 1 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 158469383930625 0 9 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 158606822875905 0 3 2 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                      · rcases e51 G with r6_11|b6_11
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 78719005098240 2 6 7 11 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                          · rcases e33 G with r3_9|b3_9
                                            · exact Or.inl (fast9 165135172051200 2 3 9 5 4 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11))
                                            · exact Or.inr (fast10 444684524065 0 1 4 5 3 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 150656300326945 0 1 4 5 8 7 6 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 169342815074320 1 6 7 8 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                            · exact Or.inr (fast10 8819300342305 0 1 4 5 8 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 8818698721825 0 1 6 7 8 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 162879496454145 0 9 8 10 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 9159457273360 1 4 5 8 9 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6))
            · exact Or.inr (fast10 132375191460385 0 1 4 5 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 167294969053185 0 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
          · exact Or.inr (fast10 131964000573985 0 1 6 7 8 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 727015961185 0 2 3 7 6 1 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
  · rcases e25 G with r2_9|b2_9
    · rcases e48 G with r6_8|b6_8
      · rcases e59 G with r9_11|b9_11
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 149078402146560 2 3 5 4 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
          · rcases e14 G with r1_6|b1_6
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 111548940982305 0 1 6 8 10 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 130041023308560 1 3 2 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                · rcases e58 G with r9_10|b9_10
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 95040169377825 0 1 6 7 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 130088272339200 2 3 4 5 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                        · rcases e17 G with r1_9|b1_9
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 95138954084385 0 1 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 57814664290560 2 3 11 10 8 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 76511386302480 1 6 7 11 10 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_9 (r9_1 G r1_9))
                                · rcases e52 G with r7_8|b7_8
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 151004389573665 0 1 6 2 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e53 G with r7_9|b7_9
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 148805903189025 0 1 6 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                        · rcases e33 G with r3_9|b3_9
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 4627417800960 2 3 9 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                                            · rcases e7 G with r0_9|b0_9
                                              · rcases e26 G with r2_10|b2_10
                                                · exact Or.inl (fast9 111705438815265 0 1 6 2 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                                · rcases e51 G with r6_11|b6_11
                                                  · rcases e13 G with r1_5|b1_5
                                                    · exact Or.inl (fast9 9446330990625 0 1 5 4 6 7 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                                    · rcases e19 G with r1_11|b1_11
                                                      · exact Or.inl (fast9 57814655469345 0 1 11 10 8 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                      · rcases e50 G with r6_10|b6_10
                                                        · rcases e30 G with r3_6|b3_6
                                                          · rcases e39 G with r4_9|b4_9
                                                            · rcases e42 G with r5_6|b5_6
                                                              · rcases e20 G with r2_4|b2_4
                                                                · exact Or.inl (fast9 7100714000640 2 3 6 7 8 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                                                                · rcases e4 G with r0_6|b0_6
                                                                  · rcases e10 G with r1_2|b1_2
                                                                    · exact Or.inl (fast9 9446327599905 0 1 2 3 6 7 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                                                    · rcases e18 G with r1_10|b1_10
                                                                      · exact Or.inl (fast9 3935632918305 0 1 10 8 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                                      · rcases e27 G with r2_11|b2_11
                                                                        · exact Or.inl (fast9 106207880693025 0 1 6 3 2 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                                                        · rcases e37 G with r4_7|b4_7
                                                                          · exact Or.inl (fast9 113903925461025 0 1 6 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                                          · exact Or.inr (fast10 73700037190945 0 1 10 11 2 3 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_7 (b7_0 G b0_7))
                                                                  · exact Or.inr (fast10 129744960193825 0 1 4 5 2 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                                                              · exact Or.inr (fast10 185819164014625 0 1 4 5 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                                            · exact Or.inr (fast10 186178250094625 0 1 3 8 9 4 5 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_0 G b0_11))
                                                          · exact Or.inr (fast10 129745211852065 0 1 4 5 2 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                                                        · exact Or.inr (fast10 185819482776865 0 1 4 5 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                                  · exact Or.inr (fast10 148436910618145 0 1 3 4 5 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                              · rcases e26 G with r2_10|b2_10
                                                · exact Or.inl (fast9 10138107060480 2 3 9 5 4 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10))
                                                · exact Or.inr (fast10 130468225975585 0 1 4 5 2 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_0 G b0_9))
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 151004377186560 2 6 4 5 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10))
                                            · exact Or.inr (fast10 186251261212705 0 1 4 5 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186253140262945 0 1 4 5 8 9 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e51 G with r6_11|b6_11
                                      · rcases e30 G with r3_6|b3_6
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 148805903189025 0 1 6 2 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                          · rcases e26 G with r2_10|b2_10
                                            · rcases e6 G with r0_8|b0_8
                                              · exact Or.inl (fast9 132392417248545 0 1 6 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                              · rcases e20 G with r2_4|b2_4
                                                · exact Or.inl (fast9 76485625316880 1 6 7 11 10 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) r5_9 (r9_1 G r1_9))
                                                · rcases e4 G with r0_6|b0_6
                                                  · rcases e13 G with r1_5|b1_5
                                                    · exact Or.inl (fast9 130019551610145 0 1 5 9 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                                    · rcases e19 G with r1_11|b1_11
                                                      · exact Or.inl (fast9 59670131672865 0 1 11 9 8 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_2 G r2_10) (r2_3 G) r3_6 (r6_0 G r0_6))
                                                      · exact Or.inr (fast10 57215952573985 0 1 11 10 3 2 4 5 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_0 G b0_7))
                                                  · exact Or.inr (fast10 185835489494785 0 6 7 8 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 185840554965025 0 1 4 5 8 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 185840672407585 0 1 4 5 8 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 92395326287905 0 1 3 10 11 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 185845253681185 0 1 3 4 5 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 151004377186560 2 6 4 5 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 8066008876065 0 1 6 2 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 160900334158080 2 10 4 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_2 G r2_11))
                                    · exact Or.inr (fast10 167349111388705 0 1 9 8 5 4 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                · exact Or.inr (fast10 186042153459745 0 1 9 8 7 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186040809060385 0 1 9 8 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 113903912812560 1 6 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 150785369637120 2 9 8 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                            · exact Or.inr (fast10 185819197560865 0 1 4 5 3 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 185818912360225 0 1 4 5 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186397292311105 0 2 3 1 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e26 G with r2_10|b2_10
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 150978674499840 2 3 4 5 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                · rcases e7 G with r0_9|b0_9
                  · rcases e52 G with r7_8|b7_8
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 151141310726400 2 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 6143816512545 0 1 3 2 10 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                        · rcases e40 G with r4_10|b4_10
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 149078402138145 0 1 5 4 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 151127087980800 2 3 8 6 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_2 G r2_10))
                              · rcases e37 G with r4_7|b4_7
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 151141291925760 2 3 6 4 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 63188639228160 2 3 11 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                                    · rcases e53 G with r7_9|b7_9
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 61127132577825 0 1 11 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                        · rcases e58 G with r9_10|b9_10
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 149079726424065 0 5 4 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                            · rcases e23 G with r2_7|b2_7
                                              · rcases e1 G with r0_3|b0_3
                                                · exact Or.inl (fast9 8350574453505 0 3 2 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                · rcases e10 G with r1_2|b1_2
                                                  · exact Or.inl (fast9 8350574445345 0 1 2 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                                  · rcases e57 G with r8_11|b8_11
                                                    · exact Or.inl (fast9 151076067344640 2 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                                                    · rcases e54 G with r7_10|b7_10
                                                      · rcases e39 G with r4_9|b4_9
                                                        · rcases e33 G with r3_9|b3_9
                                                          · exact Or.inl (fast9 10138107060480 2 3 9 5 4 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_2 G r2_10))
                                                          · rcases e18 G with r1_10|b1_10
                                                            · exact Or.inl (fast9 3918461862945 0 1 10 2 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                                                            · exact Or.inr (fast10 74101080750625 0 1 10 11 8 9 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                                        · exact Or.inr (fast10 111630506083105 0 1 2 3 10 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                                      · exact Or.inr (fast10 148474429457185 0 1 2 3 6 7 10 11 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 185819197572385 0 1 4 5 2 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 186397292184865 0 1 4 3 2 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186253140262945 0 1 4 5 8 9 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 185818595821345 0 1 6 7 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185818597053985 0 1 6 7 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 185840070787105 0 1 6 7 8 5 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 727015961185 0 2 3 7 6 1 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e20 G with r2_4|b2_4
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 111276026568960 2 3 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                  · exact Or.inr (fast10 186251261212705 0 1 4 5 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 185818595940385 0 1 6 7 3 5 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 132375191460385 0 1 4 5 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 185840924065825 0 1 4 5 8 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 186251261216545 0 1 4 5 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_407 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (r1_7 : G.red 1 7) (b0_10 : G.blue 0 10) (b1_11 : G.blue 1 11) (r3_8 : G.red 3 8) (b1_2 : G.blue 1 2) (r3_4 : G.red 3 4) (b0_11 : G.blue 0 11) (b0_5 : G.blue 0 5) (r3_6 : G.red 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · exact Or.inl (fast9 10411594563600 1 7 6 3 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_1 G r1_10))
  · rcases e6 G with r0_8|b0_8
    · exact Or.inl (fast9 589290688545 0 1 7 6 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
    · rcases e31 G with r3_7|b3_7
      · rcases e49 G with r6_9|b6_9
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 132255520788480 3 7 6 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8))
          · rcases e22 G with r2_6|b2_6
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 167568204898560 2 3 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 95137975968000 2 3 4 5 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                · rcases e38 G with r4_8|b4_8
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 619390125345 0 1 7 3 2 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 57745994031360 2 3 11 10 8 4 5 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_2 G r2_6))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 10412447965440 2 3 4 5 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 589039023120 1 7 3 2 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 4834144231680 2 3 4 10 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_2 G r2_6))
                              · exact Or.inr (fast10 93084828526465 0 5 4 10 11 3 2 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_1 G b1_2) b1_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e25 G with r2_9|b2_9
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 481951302945 0 1 7 3 2 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 6142684504320 2 3 7 6 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_2 G r2_9))
                                · exact Or.inr (fast10 98958352728865 0 1 2 3 11 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 516359012385 0 1 7 3 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                              · exact Or.inr (fast10 106215384643585 0 6 7 5 4 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 88006186124065 0 1 2 3 11 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 619390125345 0 1 7 3 2 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 516275146785 0 1 7 6 4 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                        · exact Or.inr (fast10 111776531751745 0 3 2 1 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 169694166729505 0 1 2 3 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e25 G with r2_9|b2_9
              · rcases e44 G with r5_8|b5_8
                · rcases e34 G with r3_10|b3_10
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 443195933985 0 1 7 3 2 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 113902588535040 2 3 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 3935641739520 2 3 10 8 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 149078370689280 2 3 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
                          · exact Or.inr (fast10 141245714858785 0 1 2 6 7 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 144038014043425 0 1 10 3 2 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 5030858400000 2 3 8 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                  · exact Or.inr (fast10 129786740998945 0 1 2 6 7 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_0 G b0_8))
              · rcases e54 G with r7_10|b7_10
                · rcases e43 G with r5_7|b5_7
                  · rcases e38 G with r4_8|b4_8
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 167471348916480 2 3 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 167569309962240 3 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 10412447965440 2 3 4 5 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_2 G r2_10))
                          · rcases e13 G with r1_5|b1_5
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 7732639076385 0 1 5 4 6 7 10 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_0 G r0_3))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 8351030464545 0 1 5 4 3 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 6006916726800 1 5 4 3 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                                  · exact Or.inr (fast10 144038014043425 0 1 10 3 2 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 88624086648865 0 1 5 4 11 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 53293122913825 0 1 11 7 6 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 53439716657185 0 1 11 4 5 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 76529457629185 0 5 4 11 10 7 6 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e21 G with r2_5|b2_5
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 7177772540160 2 3 7 6 4 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
            · rcases e24 G with r2_8|b2_8
              · rcases e33 G with r3_9|b3_9
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 589005346320 1 7 6 4 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_1 G r1_8))
                  · exact Or.inr (fast10 132230863716385 0 1 8 9 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 132217978827265 0 2 3 9 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 132230863716865 0 2 8 9 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
          · rcases e41 G with r4_11|b4_11
            · rcases e24 G with r2_8|b2_8
              · rcases e34 G with r3_10|b3_10
                · rcases e37 G with r4_7|b4_7
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 113903338340385 0 1 7 3 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 443192481825 0 1 7 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 111714112643905 0 3 2 1 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 9316663107840 2 3 7 6 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8))
                    · exact Or.inr (fast10 186368953484065 0 1 2 5 4 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 111714112652065 0 1 2 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 74184128465185 0 1 10 11 7 6 9 8 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_0 G b0_5))
            · exact Or.inr (fast10 106216559018785 0 1 2 5 4 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
      · rcases e41 G with r4_11|b4_11
        · rcases e49 G with r6_9|b6_9
          · rcases e42 G with r5_6|b5_6
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 113902587552000 2 3 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
              · rcases e51 G with r6_11|b6_11
                · rcases e40 G with r4_10|b4_10
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 4834395889920 2 3 4 10 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_2 G r2_7))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 8350289252385 0 1 7 6 3 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 95137897324800 2 3 4 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                        · rcases e38 G with r4_8|b4_8
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 516275146785 0 1 7 6 4 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 130041278234640 1 4 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 148803592331520 2 3 4 5 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
                                  · exact Or.inr (fast10 113251118031745 0 3 2 6 7 11 10 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10) b1_4 (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 727867155745 0 1 4 5 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 74394478577185 0 1 10 11 7 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 93022014633985 0 5 4 10 11 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 74330398554145 0 1 10 11 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 507687555105 0 1 7 6 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 185818877683585 0 4 5 6 7 3 2 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_1 G b1_2) b1_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186033622771585 0 8 9 6 7 3 2 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_1 G b1_2) b1_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e49 G with r6_9|b6_9
          · rcases e21 G with r2_5|b2_5
            · rcases e50 G with r6_10|b6_10
              · rcases e25 G with r2_9|b2_9
                · rcases e39 G with r4_9|b4_9
                  · rcases e42 G with r5_6|b5_6
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 167568237338880 2 3 4 5 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 481915410465 0 1 7 6 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 619355592225 0 1 7 6 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 550636181025 0 1 7 6 3 2 5 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_9 (r9_4 G r4_9) (r4_0 G r0_4))
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 113902620975360 2 3 4 5 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 4893672218880 2 3 8 10 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                                  · exact Or.inr (fast10 111714364302145 0 3 2 1 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 74395141825825 0 1 10 11 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 169326241399585 0 1 2 3 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 148461258481920 2 3 4 6 7 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                      · exact Or.inr (fast10 106215891288865 0 1 2 3 7 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 169832939537185 0 1 2 3 7 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 95137897324800 2 3 4 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                  · exact Or.inr (fast10 74330398554145 0 1 10 11 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 148435523683105 0 1 2 3 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · rcases e48 G with r6_8|b6_8
              · rcases e50 G with r6_10|b6_10
                · rcases e25 G with r2_9|b2_9
                  · rcases e52 G with r7_8|b7_8
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 95210956857600 2 3 4 5 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_2 G r2_9))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 361734108705 0 1 7 8 9 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 r4_6 (r6_0 G r0_6))
                        · exact Or.inr (fast10 73669869405985 0 1 10 11 4 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 73712651306785 0 1 10 11 4 5 2 3 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_8 (b8_0 G b0_8))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e53 G with r7_9|b7_9
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 297317916705 0 1 7 9 8 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                        · exact Or.inr (fast10 73669869405985 0 1 10 11 4 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 53440136115745 0 1 11 4 5 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 169326241399585 0 1 2 3 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 148435523683105 0 1 2 3 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 52821811820065 0 1 11 4 5 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_0 G b0_8))
          · exact Or.inr (fast10 186033622771585 0 8 9 6 7 3 2 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_1 G b1_2) b1_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_408 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (r1_7 : G.red 1 7) (b0_10 : G.blue 0 10) (b1_11 : G.blue 1 11) (r3_8 : G.red 3 8) (b1_2 : G.blue 1 2) (r3_4 : G.red 3 4) (b0_11 : G.blue 0 11) (b0_5 : G.blue 0 5) (b3_6 : G.blue 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · rcases e12 G with r1_4|b1_4
    · rcases e40 G with r4_10|b4_10
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 130041278234640 1 4 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
        · rcases e52 G with r7_8|b7_8
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 508215662625 0 1 4 6 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 149079724335360 2 3 4 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
              · rcases e43 G with r5_7|b5_7
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 74185091208720 1 4 10 11 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 307496117520 1 4 5 9 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 5030858400000 2 3 8 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9))
                      · exact Or.inr (fast10 99400978285345 0 1 2 3 11 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
                · rcases e38 G with r4_8|b4_8
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 307496117520 1 4 5 9 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 3880059674880 2 3 10 4 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                        · exact Or.inr (fast10 92803919000065 0 2 3 10 11 9 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                      · exact Or.inr (fast10 169906058298145 0 1 2 5 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 b5_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 106068607320865 0 1 2 3 6 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
          · rcases e59 G with r9_11|b9_11
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 132392367113505 0 1 4 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
              · rcases e46 G with r5_10|b5_10
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 113627659210785 0 1 4 5 9 11 10 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_0 G r0_3))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 298906183440 1 4 5 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 149078318142480 1 4 5 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 6141807654945 0 1 4 5 10 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 169476272187265 0 9 8 7 6 3 2 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 581526176545 0 1 2 3 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 169833006117505 0 2 3 6 7 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e7 G with r0_9|b0_9
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 149078315062305 0 1 4 2 3 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                    · exact Or.inr (fast10 129787877393185 0 1 2 4 5 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 169476272187265 0 9 8 7 6 3 2 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_1 G b1_2) b1_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169906305778465 0 1 2 3 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 131943100924705 0 1 2 3 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 169327057921345 0 5 4 1 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
  · rcases e54 G with r7_10|b7_10
    · rcases e16 G with r1_8|b1_8
      · rcases e40 G with r4_10|b4_10
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 589005476880 1 7 6 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8))
          · rcases e38 G with r4_8|b4_8
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 516275146785 0 1 7 6 4 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
              · rcases e46 G with r5_10|b5_10
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 131980637525520 1 7 6 4 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 8350295457825 0 1 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 95147005313040 1 7 6 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_1 G r1_8))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 7186897117440 2 3 4 6 7 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8))
                        · exact Or.inr (fast10 71096038815745 0 5 4 11 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e6 G with r0_8|b0_8
                  · rcases e20 G with r2_4|b2_4
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 130331655340065 0 1 7 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 131980855629345 0 1 7 4 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 314343589665 0 1 7 9 5 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_0 G r0_8))
                            · exact Or.inr (fast10 151115834344225 0 1 2 3 6 7 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                        · exact Or.inr (fast10 185819168457505 0 1 2 3 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 129744676102945 0 1 2 4 5 10 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                  · exact Or.inr (fast10 74330148993025 0 5 10 11 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 53293122913825 0 1 11 7 6 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 131943100924705 0 1 2 3 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 169614818436385 0 1 8 9 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e38 G with r4_8|b4_8
      · rcases e6 G with r0_8|b0_8
        · rcases e41 G with r4_11|b4_11
          · rcases e20 G with r2_4|b2_4
            · rcases e16 G with r1_8|b1_8
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 39532791585 0 1 7 6 5 4 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_0 G r0_8))
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 9316663099425 0 1 7 6 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e44 G with r5_8|b5_8
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 589223576865 0 1 7 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 57520511022625 0 1 11 10 9 2 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                      · exact Or.inr (fast10 186397375873825 0 1 2 3 6 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_5 G b5_6) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186367311561505 0 1 2 3 6 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186107492853025 0 1 8 9 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 57176058591265 0 1 11 10 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 148435775341345 0 1 2 3 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 57837472479265 0 1 11 10 7 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 11358445991425 0 5 4 8 9 2 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_0 G b0_10))

theorem b910_409 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (r1_7 : G.red 1 7) (b0_10 : G.blue 0 10) (b1_11 : G.blue 1 11) (r3_8 : G.red 3 8) (b1_2 : G.blue 1 2) (b3_4 : G.blue 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e42 G with r5_6|b5_6
  · rcases e46 G with r5_10|b5_10
    · rcases e1 G with r0_3|b0_3
      · exact Or.inl (fast9 516275146785 0 1 7 6 4 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
      · rcases e49 G with r6_9|b6_9
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167569026711585 0 1 7 6 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e23 G with r2_7|b2_7
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 507620447265 0 1 7 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 5787877843200 2 3 8 9 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                · rcases e44 G with r5_8|b5_8
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 57683966173440 2 3 11 10 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 371852539920 1 5 4 6 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_1 G r1_7))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 589307446305 0 1 7 2 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 169327059031585 0 1 5 4 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 132602825814625 0 2 3 4 5 1 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 186397292315425 0 1 2 3 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e17 G with r1_9|b1_9
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 113903125397520 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                · rcases e50 G with r6_10|b6_10
                  · rcases e6 G with r0_8|b0_8
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 111090201560865 0 1 7 6 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 9179225260065 0 1 7 6 9 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e52 G with r7_8|b7_8
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 131980928090145 0 1 7 6 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 9042071519265 0 1 9 7 6 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 244918355745 0 1 9 5 4 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 169738525672225 0 1 2 6 7 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169769320137505 0 1 2 3 4 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 176366792557345 0 1 2 3 4 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 653426783760 1 7 6 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 8066829975585 0 1 7 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 93012398994960 1 7 6 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 580702463265 0 1 7 6 2 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 4894271873280 2 3 8 10 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 10403006403600 1 7 6 2 3 8 9 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_1 G r1_10))
                                      · exact Or.inr (fast10 74330046756385 0 1 10 11 7 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e13 G with r1_5|b1_5
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 149079726424080 1 5 4 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                                      · exact Or.inr (fast10 52822062491425 0 1 11 5 4 3 2 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                                    · exact Or.inr (fast10 169327059031585 0 1 5 4 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 6894355218465 0 1 7 9 8 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 141400895341825 0 5 4 3 2 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 123190557098785 0 1 2 3 4 5 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 123808881394465 0 1 2 3 4 5 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 134142723703585 0 1 2 3 4 5 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
              · rcases e47 G with r5_11|b5_11
                · rcases e48 G with r6_8|b6_8
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 8350295457825 0 1 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e38 G with r4_8|b4_8
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 148460721733665 0 1 7 6 4 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e57 G with r8_11|b8_11
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 7113344090145 0 1 7 6 5 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 9316663099425 0 1 7 6 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 150920947441920 2 3 8 9 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                                    · exact Or.inr (fast10 130403799352705 0 5 4 3 2 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_1 G b1_11) b1_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 88185890244385 0 1 9 8 11 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 92566756886305 0 1 9 10 11 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 169550276814625 0 1 9 8 4 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 176147620329505 0 1 9 8 5 4 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 169696422798145 0 3 2 1 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e48 G with r6_8|b6_8
                  · rcases e6 G with r0_8|b0_8
                    · rcases e50 G with r6_10|b6_10
                      · rcases e38 G with r4_8|b4_8
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 111090201560865 0 1 7 6 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 9316663099425 0 1 7 6 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 7186408538145 0 1 7 4 5 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 92567289440545 0 1 9 10 11 5 4 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 169550276814625 0 1 9 8 4 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 134142723703585 0 1 2 3 4 5 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 169539547915585 0 8 9 1 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_1 G b1_9) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 123370344128545 0 1 9 8 6 7 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
        · rcases e16 G with r1_8|b1_8
          · rcases e39 G with r4_9|b4_9
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167538964365345 0 1 7 6 4 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e44 G with r5_8|b5_8
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 132392959606800 1 7 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_1 G r1_8))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 111089920542480 1 7 6 5 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_1 G r1_8))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 9239356833825 0 1 7 6 4 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e35 G with r3_11|b3_11
                            · exact Or.inl (fast9 95146954736400 1 7 2 3 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_1 G r1_8))
                            · rcases e38 G with r4_8|b4_8
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 451564308240 1 7 6 4 5 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_1 G r1_8))
                                · exact Or.inr (fast10 53190043731745 0 1 11 7 6 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 176431217066785 0 1 2 3 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 53053141649185 0 1 11 9 6 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 176542355637025 0 1 2 3 4 5 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 b9_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 53220106412065 0 1 11 7 6 9 8 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
            · exact Or.inr (fast10 169739372806945 0 1 2 3 4 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169760847307585 0 3 2 1 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e22 G with r2_6|b2_6
      · rcases e7 G with r0_9|b0_9
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 649420891425 0 1 7 6 2 3 8 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_5 G r5_8) r5_9 (r9_0 G r0_9))
          · rcases e53 G with r7_9|b7_9
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 92784337363200 2 3 8 10 11 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6))
              · exact Or.inr (fast10 169904617898785 0 1 2 3 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 53147006966305 0 1 11 7 9 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · rcases e53 G with r7_9|b7_9
          · rcases e38 G with r4_8|b4_8
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167156704634145 0 1 7 6 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e16 G with r1_8|b1_8
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 516275146785 0 1 7 6 4 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 30947173665 0 1 7 6 2 3 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 6005245673505 0 1 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 451564308240 1 7 6 4 5 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_8 (r8_1 G r1_8))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e4 G with r0_6|b0_6
                              · rcases e57 G with r8_11|b8_11
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 132217235177505 0 1 7 9 5 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 26730657825 0 1 7 5 4 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_0 G r0_6))
                                    · rcases e30 G with r3_6|b3_6
                                      · rcases e52 G with r7_8|b7_8
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 18145039905 0 1 7 8 3 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                                          · rcases e49 G with r6_9|b6_9
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 131959531525665 0 1 7 8 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                              · rcases e14 G with r1_6|b1_6
                                                · rcases e21 G with r2_5|b2_5
                                                  · exact Or.inl (fast9 18144056865 0 1 7 8 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                                  · rcases e26 G with r2_10|b2_10
                                                    · exact Or.inl (fast9 94576136193825 0 1 7 8 11 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 r8_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_6 (r6_0 G r0_6))
                                                    · rcases e6 G with r0_8|b0_8
                                                      · rcases e40 G with r4_10|b4_10
                                                        · exact Or.inl (fast9 9179475935265 0 1 6 7 9 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                        · rcases e47 G with r5_11|b5_11
                                                          · exact Or.inl (fast9 132324777787425 0 1 6 7 9 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                          · rcases e12 G with r1_4|b1_4
                                                            · exact Or.inl (fast9 382357178145 0 1 4 5 9 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_0 G r0_8))
                                                            · rcases e44 G with r5_8|b5_8
                                                              · rcases e51 G with r6_11|b6_11
                                                                · rcases e24 G with r2_8|b2_8
                                                                  · rcases e35 G with r3_11|b3_11
                                                                    · exact Or.inl (fast9 131980922479905 0 1 7 6 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                    · rcases e34 G with r3_10|b3_10
                                                                      · exact Or.inl (fast9 148473596896545 0 1 7 6 2 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                                      · exact Or.inr (fast10 113938239031585 0 1 4 5 7 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_0 G b0_9))
                                                                  · exact Or.inr (fast10 113976893704225 0 1 4 5 7 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_0 G b0_9))
                                                                · exact Or.inr (fast10 169326810579745 0 1 2 3 4 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                                              · exact Or.inr (fast10 130468230284065 0 1 2 3 4 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_0 G b0_9))
                                                      · exact Or.inr (fast10 53439062505505 0 1 11 7 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                                                · exact Or.inr (fast10 169325920417825 0 1 6 7 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 130431870829345 0 1 2 4 5 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                                        · exact Or.inr (fast10 169622761898785 0 1 2 9 8 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169326493057825 0 1 2 3 6 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 149159925859105 0 1 2 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 148436660077345 0 1 2 3 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 150931435946785 0 1 2 9 8 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                    · exact Or.inr (fast10 183620998611745 0 1 2 3 4 5 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 130468227068545 0 2 3 4 5 10 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11) b1_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e23 G with r2_7|b2_7
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 371821082640 1 6 4 5 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_1 G r1_7))
                · exact Or.inr (fast10 94559131965985 0 1 6 7 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 95284931068705 0 1 2 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 149123687072545 0 1 2 3 4 5 10 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_0 G b0_9))
      · exact Or.inr (fast10 63772842030625 0 1 11 7 6 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_0 G b0_10))
  · exact Or.inr (fast10 169327062237985 0 1 2 3 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_410 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (r1_7 : G.red 1 7) (b0_10 : G.blue 0 10) (b1_11 : G.blue 1 11) (b3_8 : G.blue 3 8) (r1_9 : G.red 1 9) (r5_6 : G.red 5 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · exact Or.inl (fast9 167569026711585 0 1 7 6 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
  · rcases e41 G with r4_11|b4_11
    · exact Or.inl (fast9 113903124414480 1 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
    · rcases e21 G with r2_5|b2_5
      · rcases e39 G with r4_9|b4_9
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 413196982305 0 1 7 6 4 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
          · rcases e35 G with r3_11|b3_11
            · exact Or.inl (fast9 57608540463360 2 3 11 10 8 9 4 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_5 G r5_6) (r5_2 G r2_5))
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 8350007846160 1 7 6 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
              · rcases e22 G with r2_6|b2_6
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 113903124088080 1 7 6 5 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 653429986320 1 7 6 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e50 G with r6_10|b6_10
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 8349521617680 1 3 2 5 4 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 6005246656545 0 1 7 6 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                            · rcases e49 G with r6_9|b6_9
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 653463532560 1 7 3 2 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 149078907551760 1 7 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                                  · rcases e48 G with r6_8|b6_8
                                    · rcases e4 G with r0_6|b0_6
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 9239436460065 0 1 7 4 5 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                        · rcases e51 G with r6_11|b6_11
                                          · exact Or.inl (fast9 148666154483745 0 1 9 4 5 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                          · exact Or.inr (fast10 105916169531425 0 1 3 8 9 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 8068502127120 1 2 5 4 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                                        · rcases e38 G with r4_8|b4_8
                                          · rcases e18 G with r1_10|b1_10
                                            · exact Or.inl (fast9 10411593565200 1 7 6 2 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                                            · exact Or.inr (fast10 148436655752545 0 5 4 3 2 1 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_1 G b1_2) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 141246878532385 0 1 2 3 4 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 141245463212065 0 1 3 7 6 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 141100256407585 0 1 3 8 9 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 9239356833825 0 1 7 6 4 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
                            · exact Or.inr (fast10 59374793431585 0 1 11 7 6 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                          · rcases e53 G with r7_9|b7_9
                            · rcases e10 G with r1_2|b1_2
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 10412698632720 1 2 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                                · exact Or.inr (fast10 108853071546145 0 1 10 6 7 11 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 146237037298465 0 1 2 3 10 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 64280779052065 0 1 11 2 3 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_0 G b0_10))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e37 G with r4_7|b4_7
                        · rcases e53 G with r7_9|b7_9
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 3659470866465 0 1 10 8 9 4 5 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) r2_6 (r6_0 G r0_6))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 413278697505 0 1 7 4 5 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_0 G r0_6))
                              · exact Or.inr (fast10 74247106304545 0 1 10 11 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 208461587745 0 1 9 5 2 3 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 53147006966305 0 1 11 7 9 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 111274140115200 2 3 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                            · exact Or.inr (fast10 53357459118625 0 1 11 7 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 52812334930465 0 1 11 6 7 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 8350004040720 1 7 6 2 3 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                          · exact Or.inr (fast10 148453838959105 0 2 3 8 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e49 G with r6_9|b6_9
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 8350009263120 1 7 6 2 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                              · exact Or.inr (fast10 148453838959105 0 2 3 8 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 53429568689185 0 1 11 2 3 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                          · exact Or.inr (fast10 53358969045025 0 1 11 3 4 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                · rcases e7 G with r0_9|b0_9
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 8350295457825 0 1 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 619356448545 0 1 7 6 4 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_5 r5_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 63772842030625 0 1 11 7 6 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e54 G with r7_10|b7_10
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 5722634453025 0 1 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 71096038819585 0 5 4 11 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 57901896992545 0 1 11 10 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 63773408008225 0 1 11 4 5 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_0 G b0_10))
        · rcases e30 G with r3_6|b3_6
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 8350009935120 1 7 6 3 2 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
            · exact Or.inr (fast10 57690006395425 0 1 11 10 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · rcases e54 G with r7_10|b7_10
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 5722634453025 0 1 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
              · exact Or.inr (fast10 53357547446305 0 1 11 7 6 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 113903125397520 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 8350009132560 1 7 6 4 5 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                · exact Or.inr (fast10 64214060599585 0 1 11 5 4 9 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_0 G b0_10))
      · rcases e30 G with r3_6|b3_6
        · rcases e12 G with r1_4|b1_4
          · rcases e58 G with r9_10|b9_10
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 132559941031440 1 4 5 6 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 8349486831120 1 4 5 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 113902603096080 1 4 5 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 113902605238305 0 1 4 6 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 113902620966945 0 1 4 5 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 652923332385 0 1 4 5 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 8349504725025 0 1 4 5 6 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_3 G r3_6) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 9446331973665 0 1 4 5 6 7 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 619386796065 0 1 7 4 5 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 64279889877025 0 1 11 6 7 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_0 G b0_10))
                                  · exact Or.inr (fast10 64214060603425 0 1 11 5 4 9 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_0 G b0_10))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 9316663099425 0 1 7 6 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 113902620966945 0 1 4 5 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 52820924864545 0 1 11 6 7 4 5 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 53440001999905 0 1 11 2 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e52 G with r7_8|b7_8
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 6973034790945 0 1 4 5 9 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 71095439165185 0 6 7 11 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 130041278234640 1 4 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e2 G with r0_4|b0_4
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 3661583941665 0 1 10 8 9 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_4 G r4_7) (r4_0 G r0_4))
                              · exact Or.inr (fast10 109579765568545 0 1 10 2 3 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 52803747346465 0 1 11 6 7 8 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 53504561857825 0 1 11 3 2 5 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_7 b7_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 64424514975265 0 1 11 4 5 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
          · rcases e7 G with r0_9|b0_9
            · rcases e58 G with r9_10|b9_10
              · rcases e52 G with r7_8|b7_8
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 132560743061025 0 1 7 6 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 132560749658145 0 1 7 6 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 113903405125665 0 1 7 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 481917752865 0 1 7 6 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 619385813025 0 1 7 5 4 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 7237892339745 0 1 7 6 8 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
                                      · rcases e4 G with r0_6|b0_6
                                        · rcases e40 G with r4_10|b4_10
                                          · exact Or.inl (fast9 8350294474785 0 1 7 6 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                          · rcases e14 G with r1_6|b1_6
                                            · rcases e28 G with r3_4|b3_4
                                              · exact Or.inl (fast9 619353372705 0 1 7 6 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
                                              · rcases e51 G with r6_11|b6_11
                                                · rcases e1 G with r0_3|b0_3
                                                  · exact Or.inl (fast9 7100705052705 0 1 6 7 8 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                                  · rcases e3 G with r0_5|b0_5
                                                    · exact Or.inl (fast9 130314736238625 0 1 6 7 8 10 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_0 G r0_5))
                                                    · rcases e22 G with r2_6|b2_6
                                                      · rcases e11 G with r1_3|b1_3
                                                        · exact Or.inl (fast9 9446327596065 0 1 3 2 6 7 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                                        · rcases e50 G with r6_10|b6_10
                                                          · rcases e39 G with r4_9|b4_9
                                                            · rcases e29 G with r3_5|b3_5
                                                              · exact Or.inl (fast9 619355596065 0 1 7 6 2 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                                                              · rcases e13 G with r1_5|b1_5
                                                                · exact Or.inl (fast9 9446330990625 0 1 5 4 6 7 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                                                · rcases e46 G with r5_10|b5_10
                                                                  · exact Or.inl (fast9 7238151831585 0 1 6 7 8 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                                                                  · rcases e33 G with r3_9|b3_9
                                                                    · rcases e20 G with r2_4|b2_4
                                                                      · exact Or.inl (fast9 619356575265 0 1 7 6 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                                                      · rcases e6 G with r0_8|b0_8
                                                                        · exact Or.inl (fast9 132392417252385 0 1 6 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                                                        · rcases e23 G with r2_7|b2_7
                                                                          · exact Or.inl (fast9 619390129185 0 1 7 2 3 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                                                                          · exact Or.inr (fast10 111095507556385 0 1 4 5 10 11 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_0 G b0_8))
                                                                    · rcases e38 G with r4_8|b4_8
                                                                      · exact Or.inl (fast9 149078369697825 0 1 6 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                                      · exact Or.inr (fast10 169621151168545 0 1 3 9 8 4 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_0 G b0_10))
                                                            · exact Or.inr (fast10 169685575677985 0 1 3 8 9 4 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_0 G b0_10))
                                                          · exact Or.inr (fast10 183620997624865 0 1 3 2 5 4 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
                                                      · exact Or.inr (fast10 169326778991905 0 1 4 3 2 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_0 G b0_10))
                                                · exact Or.inr (fast10 169326810449185 0 1 4 3 2 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_5 b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 167126897423905 0 1 6 7 5 2 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 148436657857825 0 1 4 5 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 176504101365025 0 1 4 5 2 3 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 169904615679265 0 1 4 5 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 175954479768865 0 1 4 5 2 3 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 169767176733985 0 1 4 5 2 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 70885583329825 0 1 4 11 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 169357007349025 0 1 4 5 2 3 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 186397290095905 0 1 4 5 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 169475121300865 0 9 8 3 2 5 4 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) (b4_1 G b1_4) b1_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e40 G with r4_10|b4_10
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 8350294474785 0 1 7 6 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
            · rcases e10 G with r1_2|b1_2
              · rcases e54 G with r7_10|b7_10
                · rcases e44 G with r5_8|b5_8
                  · rcases e48 G with r6_8|b6_8
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 75868860199440 1 2 3 11 10 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) (r7_1 G r1_7))
                      · rcases e12 G with r1_4|b1_4
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 57827563733520 1 2 11 10 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 5051005612560 1 2 3 10 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_6 r6_8 (r8_9 G) (r9_1 G r1_9))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 8068251451425 0 1 4 5 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 71095439165185 0 6 7 11 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 169327060018465 0 1 4 5 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 53502547359265 0 1 11 4 5 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 53503573649185 0 1 11 7 6 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 63774230083105 0 1 11 4 5 2 3 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_0 G b0_10))
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 7177772531745 0 1 7 6 4 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e39 G with r4_9|b4_9
                  · rcases e54 G with r7_10|b7_10
                    · rcases e48 G with r6_8|b6_8
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 4914405507105 0 1 7 10 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                        · exact Or.inr (fast10 71095439165185 0 6 7 11 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 140760953996065 0 1 2 3 8 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 148435775341345 0 1 2 3 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 53464919533345 0 1 11 7 6 3 2 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 63772841043745 0 1 11 7 6 3 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_0 G b0_10))

theorem b910_411 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (r1_7 : G.red 1 7) (b0_10 : G.blue 0 10) (b1_11 : G.blue 1 11) (b3_8 : G.blue 3 8) (r1_9 : G.red 1 9) (b5_6 : G.blue 5 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e28 G with r3_4|b3_4
  · rcases e38 G with r4_8|b4_8
    · rcases e26 G with r2_10|b2_10
      · exact Or.inl (fast9 8350003910160 1 7 6 4 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
      · rcases e53 G with r7_9|b7_9
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167431521042465 0 1 7 9 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 167569558544640 2 3 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
            · rcases e2 G with r0_4|b0_4
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 130039664934945 0 1 7 9 8 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                · rcases e39 G with r4_9|b4_9
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 130039530749985 0 1 7 9 8 10 11 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_0 G r0_4))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e52 G with r7_8|b7_8
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 130039539105825 0 1 7 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 361683846945 0 1 7 8 9 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_0 G r0_4))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 113628527788065 0 1 7 6 9 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_0 G r0_4))
                              · rcases e13 G with r1_5|b1_5
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 6895439511585 0 1 5 9 8 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 64070577317665 0 1 11 9 8 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 169904681542945 0 1 5 6 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 148804309942305 0 1 7 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                          · exact Or.inr (fast10 52812903127585 0 1 11 4 5 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 64215213705505 0 1 11 7 6 9 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 53292026993185 0 1 11 6 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · rcases e49 G with r6_9|b6_9
                · rcases e6 G with r0_8|b0_8
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 9316663099425 0 1 7 6 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 245971318305 0 1 9 7 6 2 3 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 r4_8 (r8_0 G r0_8))
                      · exact Or.inr (fast10 64425667098145 0 1 11 7 6 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 113294059935745 0 4 5 6 7 11 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 53283508605985 0 1 11 2 3 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 113903125397520 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
          · exact Or.inr (fast10 53293652941345 0 1 11 5 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 52812082289185 0 1 11 7 6 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
  · rcases e26 G with r2_10|b2_10
    · rcases e10 G with r1_2|b1_2
      · exact Or.inl (fast9 3661869023760 1 2 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7))
      · exact Or.inr (fast10 169327062237985 0 1 2 3 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 63772838824225 0 1 11 7 6 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_0 G b0_10))

theorem b910_412 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (r1_7 : G.red 1 7) (b0_10 : G.blue 0 10) (b1_11 : G.blue 1 11) (b3_8 : G.blue 3 8) (b1_9 : G.blue 1 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e20 G with r2_4|b2_4
    · rcases e43 G with r5_7|b5_7
      · rcases e35 G with r3_11|b3_11
        · exact Or.inl (fast9 57608555208960 2 3 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6))
        · rcases e48 G with r6_8|b6_8
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167156742684705 0 1 7 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 57610702291200 2 4 11 10 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_2 G r2_6))
              · rcases e13 G with r1_5|b1_5
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 6629686989840 1 5 4 2 3 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 94590617191440 1 5 4 2 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e50 G with r6_10|b6_10
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 550638024225 0 1 7 6 4 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 580702831905 0 1 7 6 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                            · rcases e29 G with r3_5|b3_5
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 652956026145 0 1 5 3 2 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e42 G with r5_6|b5_6
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 6895691178240 2 3 5 9 8 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4))
                                      · exact Or.inr (fast10 132166344612385 0 1 9 8 4 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 134363763546145 0 1 9 8 4 5 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
                                  · exact Or.inr (fast10 158555284245025 0 1 9 8 4 5 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_0 G b0_2))
                              · exact Or.inr (fast10 169548135626785 0 1 9 8 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 134366055388705 0 1 9 8 3 2 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 9239604568320 2 3 6 7 5 9 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_2 G r2_4))
                          · exact Or.inr (fast10 140962817462305 0 1 9 8 3 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 132164744730145 0 1 9 8 3 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 169685575807585 0 2 3 8 9 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 3661332291840 2 3 10 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
            · exact Or.inr (fast10 132166428170785 0 1 9 8 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
      · rcases e41 G with r4_11|b4_11
        · rcases e28 G with r3_4|b3_4
          · rcases e21 G with r2_5|b2_5
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 589290669345 0 1 7 6 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 95137880613120 2 3 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                · rcases e26 G with r2_10|b2_10
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 6895975925520 1 4 5 9 8 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_2 G r2_10) r2_6 (r6_7 G) (r7_1 G r1_7))
                    · exact Or.inr (fast10 662841012865 0 2 3 6 7 5 4 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_1 G b1_4) b1_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 150858411039265 0 1 9 8 3 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
            · exact Or.inr (fast10 169550283822625 0 1 9 8 3 2 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169550284214305 0 1 9 8 3 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e48 G with r6_8|b6_8
          · rcases e53 G with r7_9|b7_9
            · rcases e30 G with r3_6|b3_6
              · rcases e21 G with r2_5|b2_5
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 57747824451840 2 3 11 10 8 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_2 G r2_5))
                  · rcases e39 G with r4_9|b4_9
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 550636181025 0 1 7 6 3 2 5 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_9 (r9_4 G r4_9) (r4_0 G r0_4))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 3798455558400 2 3 10 8 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5))
                        · exact Or.inr (fast10 129967867973665 0 1 9 8 3 10 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 53293033626145 0 1 11 7 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 169548136863265 0 1 9 8 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 10411594548240 1 7 6 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                · exact Or.inr (fast10 73669298985505 0 1 10 11 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 53293570365985 0 1 11 4 5 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 169549831340065 0 1 9 8 6 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e3 G with r0_5|b0_5
      · rcases e47 G with r5_11|b5_11
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 148804318789665 0 1 7 6 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
          · rcases e54 G with r7_10|b7_10
            · rcases e2 G with r0_4|b0_4
              · rcases e44 G with r5_8|b5_8
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 7732645082145 0 1 3 2 6 7 10 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_0 G r0_5))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 6628015932705 0 1 7 6 2 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 150995849984545 0 1 3 8 9 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                · exact Or.inr (fast10 53220106373665 0 1 11 7 6 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
              · exact Or.inr (fast10 53220098083105 0 1 11 7 6 9 8 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_0 G b0_4))
            · exact Or.inr (fast10 57691443599905 0 1 11 10 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 169548137846305 0 1 9 8 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 169831599133825 0 5 4 2 3 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_0 G b0_10))
  · exact Or.inr (fast10 169550393923105 0 1 9 8 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_413 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (r3_10 : G.red 3 10) (b2_7 : G.blue 2 7) (r4_8 : G.red 4 8) (r1_2 : G.red 1 2) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · exact Or.inl (fast9 5525878555425 0 1 2 3 10 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
  · rcases e7 G with r0_9|b0_9
    · exact Or.inl (fast9 6141812097825 0 1 2 3 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_0 G r0_9))
    · rcases e14 G with r1_6|b1_6
      · exact Or.inl (fast9 4831997080080 1 2 3 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_1 G r1_6))
      · rcases e28 G with r3_4|b3_4
        · rcases e32 G with r3_8|b3_8
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 433950573345 0 1 2 3 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
            · rcases e9 G with r0_11|b0_11
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 158836489274145 0 1 2 3 4 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 167606810395425 0 1 2 3 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 167568154559265 0 1 2 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 151321419580705 0 1 6 7 2 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
              · rcases e40 G with r4_10|b4_10
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 7176900133665 0 1 2 3 4 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 10411007361825 0 1 2 3 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 92947394998800 1 2 3 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8))
                        · rcases e35 G with r3_11|b3_11
                          · rcases e33 G with r3_9|b3_9
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 9178351878945 0 1 2 3 9 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 167569278504960 3 4 6 7 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_3 G r3_11))
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 76373117448720 1 2 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e52 G with r7_8|b7_8
                                        · exact Or.inl (fast9 167423851499520 3 4 5 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11))
                                        · rcases e59 G with r9_11|b9_11
                                          · rcases e31 G with r3_7|b3_7
                                            · exact Or.inl (fast9 113613027348480 3 5 4 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7))
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 165506652053760 2 3 5 4 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_2 G r2_11))
                                              · exact Or.inr (fast10 169326487500865 0 5 4 1 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 169906308055105 0 5 4 1 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 169327060136545 0 2 3 5 4 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 185969808834625 0 9 8 1 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_1 G b1_8) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 169623408357985 0 2 3 9 8 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169476809066305 0 9 8 1 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_1 G b1_8) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e58 G with r9_10|b9_10
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 3880059674880 2 3 10 4 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                            · rcases e35 G with r3_11|b3_11
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 7178309280000 2 3 4 6 7 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 76454720582160 1 2 3 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8))
                                  · exact Or.inr (fast10 76593882136705 0 5 4 11 10 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_1 G b1_6) b1_8 (b8_9 G) (b9_0 G b0_9))
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 7178309280000 2 3 4 6 7 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                                · rcases e22 G with r2_6|b2_6
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 4831965622800 1 2 3 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                                      · exact Or.inr (fast10 88688930613025 0 1 5 4 11 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 169622804399905 0 1 6 9 8 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 113977744970785 0 1 6 2 3 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 3880059674880 2 3 10 4 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                            · exact Or.inr (fast10 148868996595745 0 1 6 7 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 151076067348480 3 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10))
                            · exact Or.inr (fast10 141464468653345 0 1 6 7 2 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_5 (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 169325922637345 0 1 6 7 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e13 G with r1_5|b1_5
                  · rcases e21 G with r2_5|b2_5
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 111067981689360 1 2 3 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 167568154571280 1 2 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 10411007361825 0 1 2 3 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · rcases e44 G with r5_8|b5_8
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 5516476035600 1 2 3 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 298627510800 1 2 3 9 8 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_1 G r1_5))
                                    · rcases e57 G with r8_11|b8_11
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 92384873951760 1 2 3 10 11 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                                        · exact Or.inr (fast10 130469165596705 0 1 7 5 4 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 149161048932385 0 1 6 7 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 95284982382625 0 1 6 7 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 185818597057825 0 1 6 7 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e3 G with r0_5|b0_5
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 6004374258465 0 1 2 3 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 186299626054945 0 1 6 7 2 3 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 93048153544705 0 5 4 10 11 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 95284982382625 0 1 6 7 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 92801368338960 1 2 3 10 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                      · exact Or.inr (fast10 167814093014305 0 1 6 7 2 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                  · rcases e35 G with r3_11|b3_11
                    · rcases e52 G with r7_8|b7_8
                      · rcases e30 G with r3_6|b3_6
                        · rcases e57 G with r8_11|b8_11
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 579914318625 0 1 2 3 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 167294969057280 3 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_9 (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_3 G r3_11))
                              · exact Or.inr (fast10 111739751667745 0 1 5 4 10 11 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_0 G b0_9))
                          · exact Or.inr (fast10 149160763719745 0 6 7 1 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 111052724672545 0 1 5 4 10 11 7 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 185968954441825 0 9 8 7 6 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 111053261535265 0 1 5 4 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
          · rcases e50 G with r6_10|b6_10
            · rcases e58 G with r9_10|b9_10
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 9277286990625 0 1 2 3 4 5 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 r9_10 (r10_6 G r6_10) (r6_0 G r0_6))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 5939949749025 0 1 2 3 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167606810395425 0 1 2 3 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 4880786338320 1 2 3 10 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 9315790701345 0 1 2 3 4 5 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 76373117448720 1 2 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 92874379702800 1 2 3 10 11 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_1 G r1_4))
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 7178057621760 2 3 4 7 6 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                                      · exact Or.inr (fast10 123872282509345 0 1 6 7 4 5 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_3 G b3_11) b3_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 580955759905 0 1 6 7 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 131942530508065 0 1 6 7 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 92874379702800 1 2 3 10 11 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_1 G r1_4))
                            · exact Or.inr (fast10 176292361173025 0 1 6 7 9 8 3 2 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 b5_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 727546300225 0 5 4 1 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 95074520177185 0 1 6 7 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 93086487185185 0 1 6 10 11 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e47 G with r5_11|b5_11
          · rcases e57 G with r8_11|b8_11
            · rcases e58 G with r9_10|b9_10
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 5910033875745 0 1 2 3 10 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_0 G r0_6))
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 5939949749025 0 1 2 3 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 109148162760960 2 3 10 9 8 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 4986548662800 1 2 3 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8))
                        · exact Or.inr (fast10 92360648787745 0 1 6 10 11 7 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 727831496065 0 5 4 3 2 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7) b1_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e13 G with r1_5|b1_5
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 92938807161360 1 2 3 10 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                  · exact Or.inr (fast10 151321412330785 0 1 6 7 2 3 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                · exact Or.inr (fast10 151322170250785 0 1 5 4 3 2 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
            · rcases e3 G with r0_5|b0_5
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 6077388571425 0 1 2 3 10 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · exact Or.inr (fast10 149160724943905 0 1 7 2 3 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 74109817463040 2 3 10 11 5 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_2 G r2_6))
                · exact Or.inr (fast10 141465319851265 0 5 4 3 2 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
          · rcases e54 G with r7_10|b7_10
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 3888110772480 2 3 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8))
              · exact Or.inr (fast10 71095404623905 0 1 7 11 5 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 111051806382625 0 1 6 7 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_414 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (r8_10 : G.red 8 10) (r5_9 : G.red 5 9) (b7_11 : G.blue 7 11) (b1_7 : G.blue 1 7) (r3_10 : G.red 3 10) (b2_7 : G.blue 2 7) (r4_8 : G.red 4 8) (b1_2 : G.blue 1 2) (r2_6 : G.red 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · exact Or.inl (fast9 74109817463040 2 3 10 11 5 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_2 G r2_6))
  · rcases e28 G with r3_4|b3_4
    · rcases e53 G with r7_9|b7_9
      · exact Or.inl (fast9 3799056195840 2 3 10 8 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
      · rcases e32 G with r3_8|b3_8
        · rcases e5 G with r0_7|b0_7
          · rcases e17 G with r1_9|b1_9
            · exact Or.inl (fast9 208713115425 0 1 9 5 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57202925064225 0 1 11 10 3 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_4 G r4_8) r4_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 3318265243425 0 1 10 8 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e29 G with r3_5|b3_5
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167156419810305 0 7 6 2 3 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 15440570145 0 1 8 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e50 G with r6_10|b6_10
                        · rcases e20 G with r2_4|b2_4
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 7699134965025 0 1 5 4 2 3 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 653429003265 0 7 6 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 57608555208960 2 3 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6))
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 6895691178240 2 3 5 9 8 10 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4))
                                  · exact Or.inr (fast10 141026601114145 0 1 8 9 7 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 8068503117825 0 3 4 5 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 105842229160225 0 1 8 9 7 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 298906183425 0 4 5 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                          · exact Or.inr (fast10 148723285491745 0 1 8 9 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 589005476865 0 7 6 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 74330856777505 0 1 10 11 5 3 2 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 8068251459840 2 3 4 5 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6))
            · rcases e2 G with r0_4|b0_4
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57681419784225 0 1 11 10 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                · rcases e48 G with r6_8|b6_8
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 113627810177280 2 3 4 5 9 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_2 G r2_6))
                    · rcases e29 G with r3_5|b3_5
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167155936150785 0 4 5 3 2 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 3315807647265 0 1 10 8 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 515453309985 0 1 6 2 3 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 3661617373440 2 3 10 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 287902885665 0 1 8 9 5 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
                                · rcases e33 G with r3_9|b3_9
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 57608555208960 2 3 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6))
                                    · exact Or.inr (fast10 141026601114145 0 1 8 9 7 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 123696188856865 0 1 6 7 4 5 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 148447022376225 0 1 8 6 2 3 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 287919470625 0 1 8 9 5 4 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_0 G r0_6))
                            · exact Or.inr (fast10 123697647469345 0 1 2 3 5 4 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 130031485491745 0 1 8 9 7 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 506865472545 0 1 6 2 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 57608555208960 2 3 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6))
                        · exact Or.inr (fast10 148796507986465 0 1 6 8 9 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 57608555208960 2 3 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6))
                      · exact Or.inr (fast10 95076231430945 0 1 2 3 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 74101229625600 2 3 10 11 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6))
                · rcases e33 G with r3_9|b3_9
                  · rcases e46 G with r5_10|b5_10
                    · rcases e11 G with r1_3|b1_3
                      · rcases e49 G with r6_9|b6_9
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167125859054625 0 1 3 2 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 7177046863905 0 1 3 4 5 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 57754581868800 2 3 11 10 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 8066024678160 1 3 2 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 r6_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_1 G r1_4))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 588502152225 0 1 3 2 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 88624507086625 0 1 4 5 11 3 2 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 141181037708065 0 1 2 7 6 9 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 141181222269985 0 1 3 2 7 9 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 132311846355745 0 1 2 7 9 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 148779287855905 0 1 2 3 9 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_7 G b7_9) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
        · rcases e12 G with r1_4|b1_4
          · rcases e8 G with r0_10|b0_10
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 10411101603105 0 1 4 3 2 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
              · rcases e3 G with r0_5|b0_5
                · rcases e18 G with r1_10|b1_10
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 5517288367905 0 1 4 8 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 r8_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 9931944314145 0 1 4 3 2 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_8 r8_10 (r10_0 G r0_10))
                        · rcases e39 G with r4_9|b4_9
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 9897051916065 0 1 4 5 7 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_0 G r0_10))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 57174732068385 0 1 11 10 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 53293401283105 0 1 11 5 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 158766159315745 0 1 2 3 8 9 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_0 G b0_7))
                      · exact Or.inr (fast10 167562360931105 0 1 2 3 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                  · exact Or.inr (fast10 74184118016545 0 1 10 11 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 158765741523745 0 1 2 3 8 9 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_0 G b0_5))
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 148803592331520 2 3 4 5 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
              · exact Or.inr (fast10 169760595657505 0 1 2 3 8 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 88477941340705 0 1 4 5 11 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · rcases e6 G with r0_8|b0_8
      · rcases e58 G with r9_10|b9_10
        · rcases e50 G with r6_10|b6_10
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 588502152225 0 1 3 2 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57213377336865 0 1 11 10 3 2 6 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_4 G r4_6) r4_8 (r8_0 G r0_8))
              · rcases e7 G with r0_9|b0_9
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 8834835052065 0 1 5 4 6 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_8 G r8_10) (r8_0 G r0_8))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 3917119702305 0 1 10 3 2 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 6940822566945 0 1 4 5 9 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_0 G r0_6))
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 74101229625600 2 3 10 11 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 3799056195840 2 3 10 8 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                            · exact Or.inr (fast10 105850282220065 0 1 7 9 8 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 73669868419105 0 1 10 11 5 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 3605781684480 2 3 10 9 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
                  · exact Or.inr (fast10 123873305903905 0 1 2 3 4 5 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_7 G b7_11) b7_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 111051554724385 0 1 7 6 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 3799056195840 2 3 10 8 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
          · exact Or.inr (fast10 111326365522465 0 1 7 9 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
      · rcases e53 G with r7_9|b7_9
        · exact Or.inl (fast9 3799056195840 2 3 10 8 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
        · exact Or.inr (fast10 123808881394465 0 1 2 3 4 5 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
end WildCycles.Offset
