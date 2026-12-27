import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_623 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (r0_4 : G.red 0 4) (b6_8 : G.blue 6 8) (r7_10 : G.red 7 10) (r3_5 : G.red 3 5) (r7_9 : G.red 7 9) (r2_11 : G.red 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e11 G with r1_3|b1_3
  · exact Or.inl (fast9 94559888028705 0 1 3 2 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
  · rcases e3 G with r0_5|b0_5
    · exact Or.inl (fast9 111051808081665 0 4 6 7 10 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
    · rcases e37 G with r4_7|b4_7
      · rcases e41 G with r4_11|b4_11
        · rcases e20 G with r2_4|b2_4
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 289111898145 0 1 8 9 7 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_4 (r4_0 G r0_4))
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 167561441460480 2 4 5 3 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_2 G r2_11))
              · rcases e39 G with r4_9|b4_9
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 158846768390400 2 3 5 4 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_2 G r2_11))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 167488427270400 2 3 5 8 9 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_7 r7_10 (r10_11 G) (r11_2 G r2_11))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 131942205445665 0 1 7 5 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 167471096275200 2 3 5 4 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 167539497181440 2 3 5 6 7 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_2 G r2_11))
                            · exact Or.inr (fast10 148460717251105 0 1 7 6 5 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 132310773609025 0 2 3 1 9 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · rcases e50 G with r6_10|b6_10
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 3299951081505 0 1 10 6 7 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_4 (r4_0 G r0_4))
                    · exact Or.inr (fast10 76446133989985 0 2 3 11 10 1 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 76446234652705 0 1 3 11 10 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 111274023811105 0 1 9 8 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 148803448025665 0 2 3 1 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 75894348132385 0 1 3 11 10 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))

theorem b910_624 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (r0_4 : G.red 0 4) (b6_8 : G.blue 6 8) (r7_10 : G.red 7 10) (r3_5 : G.red 3 5) (r7_9 : G.red 7 9) (b2_11 : G.blue 2 11) (r1_5 : G.red 1 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e31 G with r3_7|b3_7
  · rcases e26 G with r2_10|b2_10
    · exact Or.inl (fast9 6599086785825 0 1 5 3 2 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
    · rcases e41 G with r4_11|b4_11
      · rcases e10 G with r1_2|b1_2
        · exact Or.inl (fast9 148435686212385 0 1 2 3 5 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
        · rcases e24 G with r2_8|b2_8
          · exact Or.inl (fast9 95148292972800 2 3 5 4 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_2 G r2_8))
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 95148292964385 0 1 5 4 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e46 G with r5_10|b5_10
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 148723181617185 0 1 8 9 7 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                · rcases e45 G with r5_9|b5_9
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 414333879585 0 1 5 3 2 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 435808714785 0 1 5 3 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 105852022751265 0 1 5 9 8 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 148435516342305 0 1 5 3 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 148732036841505 0 1 5 9 8 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                              · exact Or.inr (fast10 113501355922465 0 1 9 2 3 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_0 G b0_8))
                      · exact Or.inr (fast10 113493051200545 0 1 9 2 3 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 131943814808865 0 1 5 3 2 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 148435516342305 0 1 5 3 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                        · exact Or.inr (fast10 132167569007905 0 1 9 8 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 150882205660705 0 1 9 5 4 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
              · rcases e38 G with r4_8|b4_8
                · rcases e37 G with r4_7|b4_7
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 414333879585 0 1 5 3 2 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 517094326305 0 1 5 3 6 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 517010441505 0 1 5 3 2 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                        · exact Or.inr (fast10 111276562872865 0 1 9 8 10 11 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                  · exact Or.inr (fast10 75911557219105 0 1 2 11 10 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 148657414707745 0 1 9 8 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · rcases e45 G with r5_9|b5_9
        · rcases e10 G with r1_2|b1_2
          · exact Or.inl (fast9 414335976225 0 1 2 3 5 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
          · rcases e44 G with r5_8|b5_8
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 414333879585 0 1 5 3 2 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
              · rcases e3 G with r0_5|b0_5
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 19196896545 0 1 5 8 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 94577196859425 0 1 5 8 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57618337431585 0 1 11 10 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 113612625580065 0 1 5 8 9 11 10 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_0 G r0_3))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 362509013025 0 1 5 8 9 7 6 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) (r3_0 G r0_3))
                            · rcases e42 G with r5_6|b5_6
                              · rcases e47 G with r5_11|b5_11
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 94572902940705 0 1 8 5 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 435809755905 0 3 2 5 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 111274022697505 0 1 9 8 10 11 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 140960917330465 0 1 9 8 6 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e37 G with r4_7|b4_7
                            · rcases e23 G with r2_7|b2_7
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 113612626133025 0 1 5 8 9 11 10 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_0 G r0_4))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 362928498465 0 1 5 8 9 3 2 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_4 G r4_7) (r4_0 G r0_4))
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e55 G with r7_11|b7_11
                                      · rcases e46 G with r5_10|b5_10
                                        · rcases e16 G with r1_8|b1_8
                                          · exact Or.inl (fast9 14902973985 0 1 8 5 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                          · rcases e32 G with r3_8|b3_8
                                            · exact Or.inl (fast9 435808714785 0 1 5 3 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                            · rcases e21 G with r2_5|b2_5
                                              · rcases e11 G with r1_3|b1_3
                                                · exact Or.inl (fast9 508959470625 0 1 3 2 5 8 9 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_0 G r0_4))
                                                · rcases e15 G with r1_7|b1_7
                                                  · rcases e34 G with r3_10|b3_10
                                                    · exact Or.inl (fast9 6599086789665 0 1 5 2 3 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                                    · rcases e18 G with r1_10|b1_10
                                                      · exact Or.inl (fast9 3300552959265 0 1 10 5 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                                      · rcases e38 G with r4_8|b4_8
                                                        · exact Or.inl (fast9 517010445345 0 1 5 2 3 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                                        · rcases e47 G with r5_11|b5_11
                                                          · rcases e52 G with r7_8|b7_8
                                                            · rcases e58 G with r9_10|b9_10
                                                              · exact Or.inl (fast9 6959864021025 0 1 5 8 9 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                                              · rcases e39 G with r4_9|b4_9
                                                                · exact Or.inl (fast9 581434954785 0 1 5 2 3 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                                                · rcases e14 G with r1_6|b1_6
                                                                  · rcases e22 G with r2_6|b2_6
                                                                    · exact Or.inl (fast9 582293148705 0 1 6 2 3 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                                    · exact Or.inr (fast10 74109795281185 0 1 10 11 4 9 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                                                  · exact Or.inr (fast10 132302223354145 0 1 6 8 9 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                                            · rcases e4 G with r0_6|b0_6
                                                              · rcases e50 G with r6_10|b6_10
                                                                · exact Or.inl (fast9 131943160108065 0 1 5 2 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                                · exact Or.inr (fast10 167423848260385 0 1 2 9 8 7 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                                              · exact Or.inr (fast10 113630238491425 0 1 2 3 9 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                                          · exact Or.inr (fast10 150929453523745 0 1 2 9 8 4 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_0 G b0_3))
                                                  · exact Or.inr (fast10 167560431576865 0 1 7 6 8 9 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                              · exact Or.inr (fast10 113902537253665 0 1 2 5 4 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 146458391587105 0 1 9 8 10 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 93013539857185 0 1 2 10 11 7 6 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 113630490149665 0 1 2 3 9 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 167350800262945 0 1 9 8 6 7 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                            · exact Or.inr (fast10 140962521655585 0 1 9 8 6 7 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 140960917334305 0 1 9 8 6 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 146458395899425 0 1 9 8 10 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · rcases e1 G with r0_3|b0_3
              · rcases e15 G with r1_7|b1_7
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 507620443425 0 1 7 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 113548201070625 0 1 5 9 8 11 10 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_0 G r0_3))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 289781932065 0 1 8 9 5 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 414333879585 0 1 5 3 2 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 113251932475425 0 1 5 4 6 11 10 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_0 G r0_3))
                              · rcases e37 G with r4_7|b4_7
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 132355057815585 0 1 5 4 7 9 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 57176492693025 0 1 11 10 3 2 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 167127733788705 0 1 5 4 6 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 435808714785 0 1 5 3 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                          · rcases e5 G with r0_7|b0_7
                                            · rcases e8 G with r0_10|b0_10
                                              · exact Or.inl (fast9 9897839453985 0 1 5 4 6 3 2 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_10 (r10_0 G r0_10))
                                              · exact Or.inr (fast10 169556726797345 0 1 9 2 3 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 140761805308705 0 1 2 3 8 5 4 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 123371196385825 0 1 9 8 5 4 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                                · exact Or.inr (fast10 140752105871905 0 1 8 5 4 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 132164739308065 0 1 9 8 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e8 G with r0_10|b0_10
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 131942841925665 0 1 5 3 7 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                            · exact Or.inr (fast10 123368780503585 0 1 9 8 5 4 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 169350652248865 0 1 2 3 6 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 148657413724705 0 1 9 8 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 140759842396705 0 1 7 6 8 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 132164739311905 0 1 9 8 5 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
        · rcases e14 G with r1_6|b1_6
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 435808714785 0 1 5 3 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
            · exact Or.inr (fast10 113490220390945 0 1 9 5 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 141098322729505 0 1 6 8 9 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · rcases e26 G with r2_10|b2_10
    · exact Or.inl (fast9 6599086785825 0 1 5 3 2 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
    · exact Or.inr (fast10 150858125834785 0 1 9 8 6 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))

theorem b910_625 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (r0_4 : G.red 0 4) (b6_8 : G.blue 6 8) (r7_10 : G.red 7 10) (r3_5 : G.red 3 5) (r7_9 : G.red 7 9) (b2_11 : G.blue 2 11) (b1_5 : G.blue 1 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e41 G with r4_11|b4_11
  · rcases e23 G with r2_7|b2_7
    · rcases e39 G with r4_9|b4_9
      · rcases e16 G with r1_8|b1_8
        · exact Or.inl (fast9 289113994785 0 1 8 9 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
        · rcases e50 G with r6_10|b6_10
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 113540010942720 2 3 8 9 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7))
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 7187446636800 2 3 5 4 6 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_2 G r2_8))
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 148435513193505 0 1 3 2 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                · rcases e46 G with r5_10|b5_10
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 148435686212385 0 1 2 3 5 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 95110292578560 2 3 5 4 11 10 6 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_7 G r7_9) (r7_2 G r2_7))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 148434881958945 0 1 7 2 3 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                          · exact Or.inr (fast10 148804309391905 0 1 7 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 167157278444065 0 1 5 4 7 6 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e15 G with r1_7|b1_7
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 111631367995425 0 1 7 6 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 131942352049185 0 1 7 2 3 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                            · exact Or.inr (fast10 167349113477665 0 1 9 8 3 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 95110292578560 2 3 5 4 11 10 6 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_7 G r7_9) (r7_2 G r2_7))
                            · exact Or.inr (fast10 93011982710305 0 1 5 10 11 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 95110292578560 2 3 5 4 11 10 6 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_7 G r7_9) (r7_2 G r2_7))
                        · exact Or.inr (fast10 148804309391905 0 1 7 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 167157278444065 0 1 5 4 7 6 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · rcases e45 G with r5_9|b5_9
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 132240167543040 2 3 5 9 8 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
              · exact Or.inr (fast10 148455648696865 0 1 5 4 8 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 148730526341665 0 1 5 9 8 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 148803440384545 0 1 5 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · rcases e4 G with r0_6|b0_6
      · rcases e46 G with r5_10|b5_10
        · rcases e39 G with r4_9|b4_9
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 7986649301025 0 1 8 9 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 483340469025 0 1 2 3 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 509107913985 0 4 5 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                · rcases e8 G with r0_10|b0_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 92868084629505 0 4 5 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 113252000673825 0 1 3 5 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e49 G with r6_9|b6_9
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 10331664564225 0 4 5 3 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_0 G r0_10))
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 10310189729025 0 4 5 3 2 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_0 G r0_10))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 57726397120545 0 1 11 10 4 5 7 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 r7_9 (r9_6 G r6_9) (r6_0 G r0_6))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 57176910619905 0 4 11 10 2 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 111704352948225 0 6 7 5 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 76594165069345 0 1 3 11 10 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                    · rcases e9 G with r0_11|b0_11
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 167470496612385 0 1 6 7 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                        · exact Or.inr (fast10 111070440290320 1 5 4 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6))
                                      · exact Or.inr (fast10 175945318438945 0 1 5 4 8 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 111703512873505 0 1 5 4 10 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                          · exact Or.inr (fast10 76375658609185 0 1 3 11 10 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                        · exact Or.inr (fast10 167157278444065 0 1 5 4 7 6 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                  · exact Or.inr (fast10 169549823510305 0 1 9 8 6 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 148803440384545 0 1 5 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 74395143919120 1 5 10 11 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 111276596426785 0 1 9 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
  · rcases e23 G with r2_7|b2_7
    · rcases e33 G with r3_9|b3_9
      · rcases e30 G with r3_6|b3_6
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 289650857505 0 1 8 9 3 2 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
          · rcases e46 G with r5_10|b5_10
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 130396618690560 3 5 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9))
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 4987802514945 0 4 5 10 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e34 G with r3_10|b3_10
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 57176492693025 0 1 11 10 3 2 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 6599088882465 0 1 2 3 5 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167608417666305 0 4 5 3 2 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 3300552955425 0 1 10 5 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                            · rcases e31 G with r3_7|b3_7
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 8286689829120 2 3 5 4 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 8109712561185 0 1 7 2 3 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 r9_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e7 G with r0_9|b0_9
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 9416551318785 0 4 5 3 2 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 653966599425 0 4 6 7 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 123189134386465 0 1 7 6 2 3 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_0 G b0_8))
                                    · exact Or.inr (fast10 76594165068385 0 2 3 11 10 1 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 88006181811745 0 1 5 4 11 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e15 G with r1_7|b1_7
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 7697462813985 0 1 7 6 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 95073550469665 0 1 5 4 11 10 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_0 G b0_2))
                            · exact Or.inr (fast10 148868733901345 0 1 7 6 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 88006181811745 0 1 5 4 11 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 93020409442945 0 2 3 10 11 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 146458391583265 0 1 9 8 10 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 94588202424865 0 1 5 4 11 10 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 95137824021025 0 1 5 4 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 94590618307105 0 1 5 4 11 10 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))

theorem b910_626 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (r0_4 : G.red 0 4) (b6_8 : G.blue 6 8) (r7_10 : G.red 7 10) (b3_5 : G.blue 3 5) (r4_7 : G.red 4 7) (r4_11 : G.red 4 11) (r7_9 : G.red 7 9) (r2_4 : G.red 2 4) (b1_8 : G.blue 1 8) (r5_6 : G.red 5 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · rcases e11 G with r1_3|b1_3
    · exact Or.inl (fast9 362514296865 0 1 3 8 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
    · rcases e10 G with r1_2|b1_2
      · exact Or.inl (fast9 435679740705 0 1 2 3 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
      · rcases e59 G with r9_11|b9_11
        · exact Or.inl (fast9 94847650832640 2 3 8 9 11 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4))
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 148723181625600 2 3 8 9 7 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
          · rcases e15 G with r1_7|b1_7
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 297309595425 0 1 7 9 8 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
              · exact Or.inr (fast10 130330955629345 0 1 2 3 5 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
            · exact Or.inr (fast10 111568910037520 1 2 3 5 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
  · rcases e11 G with r1_3|b1_3
    · rcases e6 G with r0_8|b0_8
      · exact Or.inl (fast9 590296200225 0 1 3 2 4 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 435679736865 0 1 3 2 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167127653102625 0 1 3 2 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e23 G with r2_7|b2_7
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 148435418821665 0 1 3 2 7 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 129743849075745 0 1 3 2 7 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_0 G r0_4))
                · exact Or.inr (fast10 113473128274465 0 1 9 8 6 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · rcases e46 G with r5_10|b5_10
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 7698886505505 0 1 3 2 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                · exact Or.inr (fast10 111276596426785 0 1 9 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 185831767701025 0 1 8 6 7 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e47 G with r5_11|b5_11
      · rcases e1 G with r0_3|b0_3
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 3299699300385 0 1 10 7 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 52778257324065 0 1 11 5 6 7 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_6 (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
            · rcases e23 G with r2_7|b2_7
              · rcases e39 G with r4_9|b4_9
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 590395745025 0 3 2 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 131942559851265 0 3 2 7 6 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                    · exact Or.inr (fast10 130403801576065 0 2 3 5 4 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11) b1_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 57608405228065 0 1 11 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 113252001653505 0 3 2 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                · exact Or.inr (fast10 111276596426785 0 1 9 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e10 G with r1_2|b1_2
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 5499295187745 0 1 2 3 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 345334432545 0 1 2 3 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 590395736865 0 1 2 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e51 G with r6_11|b6_11
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 362514285345 0 1 2 8 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 111051874566945 0 1 2 7 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167127752639265 0 1 2 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 186059711333665 0 1 9 3 2 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 140738939142945 0 1 2 3 7 6 5 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_4 G r4_11) (r4_0 G r0_4))
                    · exact Or.inr (fast10 111276277668385 0 1 9 8 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · rcases e39 G with r4_9|b4_9
            · rcases e6 G with r0_8|b0_8
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 3888109781025 0 1 10 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 53366953869345 0 1 11 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 74257674665985 0 4 10 11 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 111640216469505 0 4 6 7 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · exact Or.inr (fast10 148721838234145 0 1 8 9 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 74219020427520 2 3 10 11 5 6 7 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_2 G r2_4))
                · rcases e49 G with r6_9|b6_9
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74219020419105 0 1 10 11 5 6 7 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_0 G r0_4))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 53293653491745 0 1 11 5 6 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 150977570545920 2 3 7 6 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 92875185004800 2 3 7 10 11 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 92875279376640 2 3 7 10 11 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                                  · exact Or.inr (fast10 74174177516065 0 1 10 11 6 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 95219433816865 0 1 2 3 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 111340994822145 0 4 8 9 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 92877208171105 0 2 3 10 11 1 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 57546236795425 0 1 11 10 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 92772225318945 0 1 7 10 11 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 76098239437345 0 1 9 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e58 G with r9_10|b9_10
                            · rcases e21 G with r2_5|b2_5
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 148641932386560 2 3 9 4 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 95148359942400 2 4 5 6 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_2 G r2_8))
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 148847520456960 2 3 6 7 4 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) r4_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                                    · rcases e55 G with r7_11|b7_11
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 148847268798720 2 3 7 6 4 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) r4_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                                        · rcases e13 G with r1_5|b1_5
                                          · exact Or.inl (fast9 148847799631905 0 1 5 6 7 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                          · rcases e59 G with r9_11|b9_11
                                            · rcases e19 G with r1_11|b1_11
                                              · exact Or.inl (fast9 58550731210785 0 1 11 9 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                              · rcases e40 G with r4_10|b4_10
                                                · rcases e28 G with r3_4|b3_4
                                                  · exact Or.inl (fast9 148847805538560 2 3 4 6 7 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                                                  · rcases e46 G with r5_10|b5_10
                                                    · rcases e7 G with r0_9|b0_9
                                                      · rcases e14 G with r1_6|b1_6
                                                        · exact Or.inl (fast9 149054211489825 0 1 6 4 5 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                        · rcases e12 G with r1_4|b1_4
                                                          · exact Or.inl (fast9 149054243930145 0 1 4 5 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                          · rcases e45 G with r5_9|b5_9
                                                            · rcases e52 G with r7_8|b7_8
                                                              · exact Or.inl (fast9 95212784451585 0 4 5 6 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_0 G r0_9))
                                                              · rcases e50 G with r6_10|b6_10
                                                                · rcases e27 G with r2_11|b2_11
                                                                  · exact Or.inl (fast9 95178743481345 0 4 5 2 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                                                                  · exact Or.inr (fast10 167568153467425 0 1 4 5 3 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                                                · exact Or.inr (fast10 113295201882145 0 1 4 5 3 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_0 G b0_8))
                                                            · exact Or.inr (fast10 371636541985 0 1 4 5 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                                      · exact Or.inr (fast10 727868256865 0 2 3 4 5 1 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) (b5_1 G b1_5) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                                    · exact Or.inr (fast10 113293528748065 0 1 7 6 3 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_0 G b0_8))
                                                · exact Or.inr (fast10 5525596314145 0 1 5 4 10 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 132375190477345 0 1 5 4 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 75892886313505 0 1 7 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 169342564402960 1 7 6 8 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                            · exact Or.inr (fast10 148868733901345 0 1 7 6 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 94601831084065 0 1 7 6 11 10 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) b4_8 (b8_0 G b0_8))
                  · rcases e55 G with r7_11|b7_11
                    · rcases e23 G with r2_7|b2_7
                      · rcases e15 G with r1_7|b1_7
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 106133815099425 0 1 7 6 5 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 106142404911360 2 3 7 6 5 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_2 G r2_8))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 73669264607265 0 1 10 11 5 6 7 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_0 G r0_4))
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e40 G with r4_10|b4_10
                                      · rcases e33 G with r3_9|b3_9
                                        · exact Or.inl (fast9 111259390583040 2 3 9 4 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_2 G r2_7))
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 132238560264225 0 1 7 9 8 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                          · rcases e12 G with r1_4|b1_4
                                            · rcases e8 G with r0_10|b0_10
                                              · exact Or.inl (fast9 150634711176225 0 1 4 2 3 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_0 G r0_10))
                                              · rcases e26 G with r2_10|b2_10
                                                · exact Or.inl (fast9 111053232079905 0 1 4 2 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) (r7_0 G r0_7))
                                                · rcases e38 G with r4_8|b4_8
                                                  · rcases e58 G with r9_10|b9_10
                                                    · exact Or.inl (fast9 95075816374305 0 1 4 5 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                                    · rcases e7 G with r0_9|b0_9
                                                      · exact Or.inl (fast9 95212718456865 0 1 4 5 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_0 G r0_9))
                                                      · rcases e28 G with r3_4|b3_4
                                                        · rcases e25 G with r2_9|b2_9
                                                          · exact Or.inl (fast9 95212718465280 2 3 4 5 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9))
                                                          · rcases e51 G with r6_11|b6_11
                                                            · rcases e4 G with r0_6|b0_6
                                                              · exact Or.inl (fast9 148435831575585 0 1 4 2 3 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                              · rcases e13 G with r1_5|b1_5
                                                                · exact Or.inl (fast9 70370442446625 0 1 5 11 6 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_0 G r0_4))
                                                                · exact Or.inr (fast10 130395378042145 0 1 5 3 2 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                                            · exact Or.inr (fast10 169831736296225 0 1 2 3 5 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_0 G b0_10))
                                                        · exact Or.inr (fast10 151350359180065 0 1 2 3 4 5 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 150856437955105 0 1 9 8 4 5 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                            · rcases e50 G with r6_10|b6_10
                                              · rcases e59 G with r9_11|b9_11
                                                · exact Or.inl (fast9 113611415027745 0 1 7 8 9 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 130330787011105 0 1 4 5 3 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 113911261253665 0 1 4 5 3 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 94781347174945 0 1 9 8 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 111633330357025 0 1 2 3 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 148667407309345 0 1 9 6 7 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 113250575910945 0 1 7 6 5 11 10 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_0 G r0_4))
                              · exact Or.inr (fast10 93022414988065 0 1 2 10 11 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 148804309391905 0 1 7 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 167569306723105 0 1 2 7 6 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                    · exact Or.inr (fast10 111714112652065 0 1 2 3 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e13 G with r1_5|b1_5
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 129743785101345 0 1 5 6 7 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
                · exact Or.inr (fast10 76373118460705 0 1 2 11 10 8 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
              · exact Or.inr (fast10 148803440384545 0 1 5 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · rcases e50 G with r6_10|b6_10
        · rcases e15 G with r1_7|b1_7
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 111051547318305 0 1 7 6 10 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
            · rcases e39 G with r4_9|b4_9
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 111639957798945 0 1 7 6 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 111631367995425 0 1 7 6 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 148868671537185 0 1 7 5 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 5940812777505 0 1 7 6 10 9 8 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_4 (r4_0 G r0_4))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167126690583585 0 1 7 2 3 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 57176299767585 0 1 11 10 6 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_0 G r0_4))
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e55 G with r7_11|b7_11
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 148847192527905 0 1 7 2 3 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 94559200150305 0 1 2 7 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e38 G with r4_8|b4_8
                                          · rcases e30 G with r3_6|b3_6
                                            · exact Or.inl (fast9 148434976330785 0 1 7 2 3 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                            · rcases e7 G with r0_9|b0_9
                                              · exact Or.inl (fast9 132560676344865 0 1 7 2 3 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                              · rcases e52 G with r7_8|b7_8
                                                · exact Or.inl (fast9 6958778744865 0 1 7 8 9 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                                · rcases e22 G with r2_6|b2_6
                                                  · exact Or.inl (fast9 75867208910625 0 1 7 11 10 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_0 G r0_4))
                                                  · exact Or.inr (fast10 186059962991905 0 1 9 3 2 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                          · rcases e8 G with r0_10|b0_10
                                            · exact Or.inl (fast9 9896551928865 0 1 7 2 3 4 5 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_6 r6_10 (r10_0 G r0_10))
                                            · exact Or.inr (fast10 169694166729505 0 1 2 3 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 123370343537185 0 1 9 8 6 7 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 186040811283745 0 1 9 8 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 111326517461025 0 1 7 9 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_0 G r0_6))
                              · exact Or.inr (fast10 92374451648545 0 1 8 10 11 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · rcases e31 G with r3_7|b3_7
                      · rcases e38 G with r4_8|b4_8
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 148434976326945 0 1 7 3 2 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 92361443411745 0 1 6 10 11 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_0 G r0_7))
                              · exact Or.inr (fast10 132602876941345 0 1 6 2 3 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 95076235620385 0 1 3 5 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 92599501691425 0 1 9 10 11 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 92593169930785 0 1 9 10 11 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 113490221373985 0 1 9 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 129764727757345 0 1 7 6 8 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 129965802691105 0 1 9 8 6 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_627 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (_r0_4 : G.red 0 4) (b6_8 : G.blue 6 8) (r7_10 : G.red 7 10) (b3_5 : G.blue 3 5) (_r4_7 : G.red 4 7) (r4_11 : G.red 4 11) (r7_9 : G.red 7 9) (r2_4 : G.red 2 4) (_b1_8 : G.blue 1 8) (b5_6 : G.blue 5 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · rcases e46 G with r5_10|b5_10
    · rcases e32 G with r3_8|b3_8
      · exact Or.inl (fast9 148723181625600 2 3 8 9 7 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4))
      · rcases e5 G with r0_7|b0_7
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 131943912256545 0 1 3 2 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
          · rcases e12 G with r1_4|b1_4
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 95148356861985 0 1 4 6 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 129744927728385 0 3 2 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 129744927720225 0 1 2 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e38 G with r4_8|b4_8
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 111671419011105 0 1 4 5 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_0 G r0_9))
                        · rcases e55 G with r7_11|b7_11
                          · rcases e23 G with r2_7|b2_7
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 113457022705920 2 3 9 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4))
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 131943912133665 0 1 4 2 3 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 129744922432545 0 1 4 2 3 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 111602967969825 0 1 4 5 10 11 6 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 131942847808545 0 1 4 2 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 95137982071585 0 1 2 3 11 10 8 9 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 132668122488865 0 1 7 6 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 132667335000865 0 1 2 3 6 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_5 G b5_6) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 111602967969825 0 1 4 5 10 11 6 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_7 G r7_9) (r7_0 G r0_7))
                              · exact Or.inr (fast10 167569306723105 0 1 2 7 6 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                          · exact Or.inr (fast10 150678027649825 0 1 2 3 5 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                      · rcases e55 G with r7_11|b7_11
                        · rcases e31 G with r3_7|b3_7
                          · rcases e50 G with r6_10|b6_10
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 111632915300385 0 1 4 5 10 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                              · rcases e58 G with r9_10|b9_10
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 8132923425825 0 1 4 2 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 8132927619105 0 1 4 5 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 9416296584225 0 1 4 2 3 7 6 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_0 G r0_9))
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 129744927654945 0 1 4 2 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 94560483247905 0 1 4 6 11 10 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 r6_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_0 G r0_7))
                                            · exact Or.inr (fast10 93084834095905 0 1 2 10 11 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 167156710285345 0 1 7 6 5 4 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                · exact Or.inr (fast10 92590913853985 0 1 9 10 11 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 94601076097825 0 1 2 3 11 10 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 225609882145 0 1 9 8 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 150678027649825 0 1 2 3 5 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (fast10 94601109521185 0 1 2 3 11 10 4 5 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 b6_8 (b8_0 G b0_8))
            · exact Or.inr (fast10 148459927869985 0 1 4 5 6 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 111276856471585 0 1 9 8 10 11 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 b5_6 (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 148657498266145 0 1 9 8 6 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 111274138573345 0 1 9 8 10 11 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))

theorem b910_628 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (b0_4 : G.blue 0 4) (r2_5 : G.red 2 5) (r1_5 : G.red 1 5) (r7_8 : G.red 7 8) (r3_6 : G.red 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · exact Or.inl (fast9 654817907745 0 1 5 2 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
  · rcases e47 G with r5_11|b5_11
    · rcases e58 G with r9_10|b9_10
      · exact Or.inl (fast9 148868994965760 2 3 6 7 8 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
      · rcases e23 G with r2_7|b2_7
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 40889509665 0 1 5 4 6 3 2 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_8 (r8_0 G r0_8))
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 106070984106240 2 3 6 4 5 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7))
            · rcases e15 G with r1_7|b1_7
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150633972782625 0 1 7 6 3 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e54 G with r7_10|b7_10
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167127750300705 0 1 5 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 131943884993040 1 2 3 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 132304645136640 2 3 6 8 9 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e28 G with r3_4|b3_4
                              · rcases e46 G with r5_10|b5_10
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 52779112949025 0 1 11 5 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 131943814682145 0 1 5 4 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                    · rcases e31 G with r3_7|b3_7
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 132313182839040 2 3 4 5 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 3301089699105 0 1 10 5 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                          · rcases e29 G with r3_5|b3_5
                                            · rcases e55 G with r7_11|b7_11
                                              · rcases e26 G with r2_10|b2_10
                                                · exact Or.inl (fast9 148436489098785 0 1 5 4 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                · rcases e25 G with r2_9|b2_9
                                                  · exact Or.inl (fast9 517815424545 0 1 5 4 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                                  · rcases e40 G with r4_10|b4_10
                                                    · exact Or.inl (fast9 148436489229345 0 1 5 2 3 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                    · rcases e44 G with r5_8|b5_8
                                                      · rcases e49 G with r6_9|b6_9
                                                        · exact Or.inl (fast9 517915825185 0 1 5 2 3 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                                        · rcases e37 G with r4_7|b4_7
                                                          · rcases e42 G with r5_6|b5_6
                                                            · rcases e24 G with r2_8|b2_8
                                                              · exact Or.inl (fast9 36862977825 0 1 5 4 6 3 2 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                                              · rcases e3 G with r0_5|b0_5
                                                                · rcases e16 G with r1_8|b1_8
                                                                  · exact Or.inl (fast9 15439717665 0 1 8 5 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                                                                  · rcases e14 G with r1_6|b1_6
                                                                    · exact Or.inl (fast9 517868635425 0 1 6 3 2 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                                                    · exact Or.inr (fast10 150993921275425 0 1 6 8 9 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                                                · exact Or.inr (fast10 97263840477985 0 1 2 3 11 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                                            · exact Or.inr (fast10 88467880690465 0 1 2 3 11 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                                          · exact Or.inr (fast10 88470287172385 0 1 2 3 11 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                                      · exact Or.inr (fast10 99398437126945 0 1 2 3 11 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_0 G b0_10))
                                              · exact Or.inr (fast10 99610609599265 0 1 2 3 11 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                            · exact Or.inr (fast10 111274022831905 0 1 9 8 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 186398728536865 0 1 2 3 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 97199414985505 0 1 2 3 11 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                              · rcases e42 G with r5_6|b5_6
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 52779079268385 0 1 11 5 4 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_7 (r7_0 G r0_7))
                                      · rcases e44 G with r5_8|b5_8
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 517882271265 0 1 5 6 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                          · rcases e31 G with r3_7|b3_7
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 131943881528865 0 1 5 6 3 2 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                              · rcases e57 G with r8_11|b8_11
                                                · exact Or.inl (fast9 131969636901120 2 3 6 4 5 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7))
                                                · rcases e3 G with r0_5|b0_5
                                                  · rcases e55 G with r7_11|b7_11
                                                    · rcases e26 G with r2_10|b2_10
                                                      · exact Or.inl (fast9 8798596261665 0 1 5 4 6 3 2 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                                      · rcases e18 G with r1_10|b1_10
                                                        · exact Or.inl (fast9 3301056018465 0 1 10 5 4 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_7 (r7_0 G r0_7))
                                                        · rcases e29 G with r3_5|b3_5
                                                          · rcases e14 G with r1_6|b1_6
                                                            · exact Or.inl (fast9 517868635425 0 1 6 3 2 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                                            · exact Or.inr (fast10 130103200356385 0 1 6 8 9 10 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_0 G b0_4))
                                                          · exact Or.inr (fast10 130038734947105 0 1 2 9 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                                                    · exact Or.inr (fast10 99610609599265 0 1 2 3 11 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 130038735930145 0 1 2 9 8 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) (b5_0 G b0_5))
                                            · exact Or.inr (fast10 186398728536865 0 1 2 3 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 186397292315425 0 1 2 3 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 184271283503905 0 1 2 3 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 11649679704865 0 1 2 3 4 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 11648075383585 0 1 2 3 4 5 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 b6_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 95076231430945 0 1 2 3 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 95137830683425 0 1 2 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 517914973200 1 5 4 2 3 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 361692690465 0 1 7 8 9 6 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_5 (r5_0 G r0_5))
                          · exact Or.inr (fast10 111274023811105 0 1 9 8 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 5722633472545 0 1 9 8 10 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e20 G with r2_4|b2_4
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 589039026960 1 7 2 3 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8))
                          · exact Or.inr (fast10 76417796289025 0 2 3 11 10 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 129949940484385 0 1 9 6 7 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
                      · exact Or.inr (fast10 148723527096865 0 1 8 9 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · rcases e50 G with r6_10|b6_10
                · rcases e49 G with r6_9|b6_9
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 76384218128640 2 3 5 11 10 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 92395809480960 2 3 6 10 11 5 4 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_7 G r7_8) (r7_2 G r2_7))
                      · exact Or.inr (fast10 76098239437345 0 1 9 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 148804309391905 0 1 7 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 146742725089825 0 1 7 6 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · rcases e4 G with r0_6|b0_6
          · rcases e37 G with r4_7|b4_7
            · rcases e48 G with r6_8|b6_8
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 444683277345 0 1 5 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                · rcases e59 G with r9_11|b9_11
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 73703674478625 0 1 10 11 5 4 7 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 r7_8 (r8_6 G r6_8) (r6_0 G r0_6))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 111566224622625 0 1 5 2 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 141245791076385 0 1 5 4 7 8 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_0 G r0_6))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 106069474148385 0 1 7 4 5 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                          · exact Or.inr (fast10 97483745158945 0 1 7 6 11 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 435019613985 0 1 5 7 8 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_0 G r0_6))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 14116292385 0 1 8 7 4 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_0 G r0_6))
                        · rcases e55 G with r7_11|b7_11
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 132239512829985 0 1 5 9 8 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                            · exact Or.inr (fast10 92921627567905 0 1 8 10 11 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e28 G with r3_4|b3_4
                              · rcases e49 G with r6_9|b6_9
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 131941549757985 0 1 5 4 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 131968661717025 0 1 5 4 7 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                      · rcases e45 G with r5_9|b5_9
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 4400348620065 0 1 5 10 2 3 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_2 G r2_10) (r2_3 G) r3_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                                          · rcases e10 G with r1_2|b1_2
                                            · exact Or.inl (fast9 36396417825 0 1 2 3 4 5 7 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_7 r7_8 (r8_6 G r6_8) (r6_0 G r0_6))
                                            · rcases e29 G with r3_5|b3_5
                                              · rcases e24 G with r2_8|b2_8
                                                · exact Or.inl (fast9 32366679585 0 1 5 4 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                                · rcases e14 G with r1_6|b1_6
                                                  · rcases e9 G with r0_11|b0_11
                                                    · exact Or.inl (fast9 167125888422945 0 1 5 2 3 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                                    · rcases e6 G with r0_8|b0_8
                                                      · exact Or.inl (fast9 40923190305 0 1 5 2 3 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                                                      · rcases e40 G with r4_10|b4_10
                                                        · exact Or.inl (fast9 4979571237120 2 3 4 10 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                                                        · exact Or.inr (fast10 150922735539745 0 1 8 9 3 2 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 132668368905505 0 1 6 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 130038734947105 0 1 2 9 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 92921627571745 0 1 8 10 11 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 132229168260385 0 1 8 9 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 93061354907425 0 1 8 10 11 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 111340316956705 0 1 8 9 10 11 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_0 G b0_4))
                            · exact Or.inr (fast10 289786189345 0 1 8 9 3 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 14116292385 0 1 8 7 4 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_0 G r0_6))
                      · exact Or.inr (fast10 113540010629665 0 1 8 9 3 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · rcases e41 G with r4_11|b4_11
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 73667436709665 0 1 10 11 4 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_0 G r0_6))
                  · exact Or.inr (fast10 74395141821985 0 1 10 11 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 158554707887905 0 1 9 8 6 7 2 3 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_0 G b0_4))
            · exact Or.inr (fast10 111276429309985 0 1 9 8 10 11 3 2 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_4 G b4_7) (b4_0 G b0_4))
          · exact Or.inr (fast10 111276596426785 0 1 9 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
    · rcases e26 G with r2_10|b2_10
      · rcases e28 G with r3_4|b3_4
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 151141245722880 2 3 4 5 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
          · rcases e15 G with r1_7|b1_7
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167125854742305 0 1 5 4 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 7114884072720 1 5 4 3 2 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 129779150046480 1 5 4 3 2 10 11 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_1 G r1_7))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 40923190305 0 1 5 2 3 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 517917188880 1 3 2 5 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
                        · exact Or.inr (fast10 148803447042625 0 2 3 1 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                    · rcases e31 G with r3_7|b3_7
                      · rcases e14 G with r1_6|b1_6
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 9897302587425 0 1 5 4 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 167127179028240 1 5 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 129744672867600 1 5 4 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                              · rcases e18 G with r1_10|b1_10
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 9913629046800 1 6 7 8 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_1 G r1_10))
                                  · exact Or.inr (fast10 113491635208225 0 1 9 6 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 144398780242465 0 1 10 8 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · rcases e54 G with r7_10|b7_10
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 8798596261665 0 1 5 4 6 3 2 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_10 (r10_7 G r7_10) (r7_0 G r0_7))
                            · exact Or.inr (fast10 76375943819905 0 2 3 11 10 8 9 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 146742976748065 0 1 6 7 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 141181037720065 0 2 3 7 6 9 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
            · rcases e49 G with r6_9|b6_9
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 10403891585280 2 3 4 5 7 8 9 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_2 G r2_10))
                · exact Or.inr (fast10 146742725089825 0 1 7 6 10 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 148804309391905 0 1 7 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 146458394916385 0 1 9 8 10 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))

theorem b910_629 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (_r5_7 : G.red 5 7) (b0_4 : G.blue 0 4) (r2_5 : G.red 2 5) (r1_5 : G.red 1 5) (r7_8 : G.red 7 8) (b3_6 : G.blue 3 6) (r7_11 : G.red 7 11) (r5_10 : G.red 5 10) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · rcases e1 G with r0_3|b0_3
    · exact Or.inl (fast9 654819271425 0 3 2 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
    · rcases e33 G with r3_9|b3_9
      · exact Or.inl (fast9 620173231905 0 1 5 4 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
      · rcases e47 G with r5_11|b5_11
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 106207835599905 0 1 3 2 5 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 106207917637665 0 1 5 4 6 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e15 G with r1_7|b1_7
              · rcases e44 G with r5_8|b5_8
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 71022924559905 0 1 5 11 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 111705391890465 0 1 5 4 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 654532937505 0 1 5 4 6 7 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) r2_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 150856549426465 0 1 9 8 2 3 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 111705391890465 0 1 5 4 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 148657413724705 0 1 9 8 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 95138693028385 0 1 7 6 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · rcases e10 G with r1_2|b1_2
          · exact Or.inl (fast9 654819263265 0 1 2 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
          · exact Or.inr (fast10 148803447046945 0 1 2 3 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
  · rcases e15 G with r1_7|b1_7
    · rcases e1 G with r0_3|b0_3
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 105555082647585 0 1 5 4 6 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
        · rcases e45 G with r5_9|b5_9
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 361589348385 0 1 7 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
            · exact Or.inr (fast10 111274130835745 0 1 9 8 10 11 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_0 G b0_4))
          · exact Or.inr (fast10 95137897787905 0 2 3 6 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
      · rcases e33 G with r3_9|b3_9
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 74103488804880 1 5 10 11 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_1 G r1_7))
          · rcases e54 G with r7_10|b7_10
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 4987802383905 0 1 5 10 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e16 G with r1_8|b1_8
                · exact Or.inl (fast9 589822129680 1 5 4 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 9020884066560 2 3 9 8 7 6 4 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_10 (r10_5 G r5_10) (r5_2 G r2_5))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 517881423120 1 5 4 6 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e37 G with r4_7|b4_7
                        · rcases e53 G with r7_9|b7_9
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 111258033987840 2 3 9 7 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                            · rcases e44 G with r5_8|b5_8
                              · rcases e5 G with r0_7|b0_7
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 371790988065 0 1 2 3 9 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_0 G r0_7))
                                  · rcases e45 G with r5_9|b5_9
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 141100684699425 0 1 5 8 9 3 2 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 414820104225 0 1 5 4 6 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_0 G r0_7))
                                        · exact Or.inr (fast10 151075559195425 0 1 2 3 6 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 106133030847265 0 1 2 3 6 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 111276848085025 0 1 9 8 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 129755395762465 0 1 8 5 4 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 150922299338785 0 1 8 9 7 6 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                        · exact Or.inr (fast10 92374412453665 0 1 8 10 11 3 2 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                      · exact Or.inr (fast10 92372005971745 0 1 8 10 11 3 2 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 94783351593505 0 1 9 8 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · rcases e41 G with r4_11|b4_11
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 111053229204240 1 3 2 5 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_1 G r1_7))
            · rcases e45 G with r5_9|b5_9
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 111053227115280 1 5 2 3 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_1 G r1_7))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 92399899901985 0 1 5 10 11 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150634539451425 0 1 5 2 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 131955447701760 2 3 8 7 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 70950268903680 2 3 4 11 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 158627758866465 0 1 5 9 8 7 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 150857876701440 2 5 9 8 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_2 G r2_10))
                                · rcases e42 G with r5_6|b5_6
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e58 G with r9_10|b9_10
                                      · exact Or.inl (fast9 113800335654945 0 1 7 6 4 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_0 G r0_5))
                                      · rcases e44 G with r5_8|b5_8
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 73669268539425 0 1 10 11 4 6 7 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_2 G r2_7) r2_5 (r5_0 G r0_5))
                                          · rcases e29 G with r3_5|b3_5
                                            · rcases e53 G with r7_9|b7_9
                                              · rcases e48 G with r6_8|b6_8
                                                · exact Or.inl (fast9 123442570985505 0 1 7 9 8 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                                · rcases e37 G with r4_7|b4_7
                                                  · rcases e54 G with r7_10|b7_10
                                                    · rcases e16 G with r1_8|b1_8
                                                      · exact Or.inl (fast9 131955447693345 0 1 8 7 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                                      · rcases e31 G with r3_7|b3_7
                                                        · rcases e24 G with r2_8|b2_8
                                                          · exact Or.inl (fast9 106143493136640 2 3 5 4 6 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_2 G r2_8))
                                                          · rcases e25 G with r2_9|b2_9
                                                            · exact Or.inl (fast9 106207917646080 2 3 5 4 6 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9))
                                                            · rcases e5 G with r0_7|b0_7
                                                              · rcases e10 G with r1_2|b1_2
                                                                · exact Or.inl (fast9 140740027368225 0 1 2 3 5 4 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                                                · rcases e12 G with r1_4|b1_4
                                                                  · exact Or.inl (fast9 70370448344865 0 1 4 11 6 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                                  · rcases e22 G with r2_6|b2_6
                                                                    · exact Or.inl (fast9 131943915078945 0 1 5 3 2 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                                                    · exact Or.inr (fast10 186397386556705 0 1 4 3 2 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                                              · exact Or.inr (fast10 76384533755425 0 1 3 11 10 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                                        · exact Or.inr (fast10 186042497923105 0 1 9 8 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 7921614886945 0 1 9 8 6 7 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 5942490575905 0 1 3 2 10 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                              · rcases e57 G with r8_11|b8_11
                                                · exact Or.inl (fast9 106133819031585 0 1 7 6 4 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                                · exact Or.inr (fast10 151076883937825 0 1 3 6 7 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 123506995494945 0 1 7 8 9 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                              · rcases e37 G with r4_7|b4_7
                                                · rcases e12 G with r1_4|b1_4
                                                  · exact Or.inl (fast9 70950268895265 0 1 4 11 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                                  · exact Or.inr (fast10 186332966244385 0 1 4 5 3 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 6006915085345 0 1 3 2 10 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 186040809060385 0 1 9 8 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                    · rcases e37 G with r4_7|b4_7
                                      · rcases e38 G with r4_8|b4_8
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 130032690397440 2 4 8 9 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7))
                                          · exact Or.inr (fast10 113473047058465 0 1 9 8 3 11 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_2 G b2_10) b2_4 (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 186178244671585 0 5 4 8 9 1 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 5723447260705 0 1 9 8 10 2 3 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 5721040778785 0 1 9 8 10 2 3 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 95147005313280 2 7 6 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e42 G with r5_6|b5_6
                            · rcases e5 G with r0_7|b0_7
                              · rcases e31 G with r3_7|b3_7
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 131955447701760 2 3 8 7 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 92361396225825 0 1 5 10 11 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_0 G r0_7))
                                    · exact Or.inr (fast10 111274130835745 0 1 9 8 10 11 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_0 G b0_4))
                                · exact Or.inr (fast10 169550142268705 0 1 9 8 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 148668833350945 0 1 9 3 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 129763991237665 0 1 3 2 8 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 129766397719585 0 1 3 2 8 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
              · rcases e27 G with r2_11|b2_11
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150634539451425 0 1 5 2 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 87997709317665 0 1 5 4 11 2 3 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_0 G r0_7))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 92361530476065 0 1 5 10 11 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_2 G r2_11) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 76373117450785 0 1 3 11 10 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                    · exact Or.inr (fast10 130041563480065 0 4 5 9 8 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 95137830679585 0 1 3 2 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
          · rcases e22 G with r2_6|b2_6
            · rcases e29 G with r3_5|b3_5
              · rcases e53 G with r7_9|b7_9
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 590393394465 0 1 5 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 92868084506880 2 3 5 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 92803659997440 2 3 5 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158331944977185 0 1 2 3 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 150660747117345 0 1 2 3 5 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 148870281572880 1 2 3 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 509109879585 0 1 2 3 5 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 111641001918720 2 6 4 5 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_2 G r2_8))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 582310232865 0 1 2 6 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 92593740351265 0 1 9 10 11 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 150635077251600 1 2 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                              · exact Or.inr (fast10 74247106304545 0 1 10 11 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e37 G with r4_7|b4_7
                            · rcases e3 G with r0_5|b0_5
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 18112599585 0 1 7 8 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 75867251304225 0 1 7 11 10 3 2 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_0 G r0_5))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 581524534305 0 1 3 2 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                      · rcases e54 G with r7_10|b7_10
                                        · rcases e9 G with r0_11|b0_11
                                          · exact Or.inl (fast9 167127750296865 0 1 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e44 G with r5_8|b5_8
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 92359909443105 0 1 7 10 11 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                              · rcases e47 G with r5_11|b5_11
                                                · rcases e5 G with r0_7|b0_7
                                                  · rcases e16 G with r1_8|b1_8
                                                    · exact Or.inl (fast9 290318214945 0 1 8 9 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                    · rcases e19 G with r1_11|b1_11
                                                      · exact Or.inl (fast9 57177160050465 0 1 11 10 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                      · rcases e31 G with r3_7|b3_7
                                                        · rcases e58 G with r9_10|b9_10
                                                          · exact Or.inl (fast9 130105450963200 2 3 5 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                                                          · rcases e8 G with r0_10|b0_10
                                                            · exact Or.inl (fast9 150635075880225 0 1 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                                            · rcases e18 G with r1_10|b1_10
                                                              · exact Or.inl (fast9 3301056022305 0 1 10 5 4 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                                                              · rcases e48 G with r6_8|b6_8
                                                                · exact Or.inl (fast9 582340330785 0 1 5 3 2 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                                · exact Or.inr (fast10 167632658121505 0 1 2 3 6 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                                        · rcases e49 G with r6_9|b6_9
                                                          · exact Or.inl (fast9 517915821345 0 1 5 3 2 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                                          · exact Or.inr (fast10 167568233612065 0 1 2 3 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 76375943840545 0 1 2 11 10 8 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_6 (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 148803447046945 0 1 2 3 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 113627664892705 0 1 2 3 9 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 149161613738785 0 1 2 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 130451051660065 0 1 2 3 8 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_0 G b0_9))
                              · exact Or.inr (fast10 148803448029985 0 1 2 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 141465032803105 0 1 2 3 6 7 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 141463428481825 0 1 2 3 6 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 167569559007745 0 2 3 6 7 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
              · exact Or.inr (fast10 111274021591585 0 1 9 8 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · rcases e42 G with r5_6|b5_6
              · rcases e37 G with r4_7|b4_7
                · rcases e14 G with r1_6|b1_6
                  · rcases e5 G with r0_7|b0_7
                    · rcases e53 G with r7_9|b7_9
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 36831524385 0 1 6 4 5 2 3 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_0 G r0_7))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 6599541553185 0 1 6 4 5 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
                          · rcases e45 G with r5_9|b5_9
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 590345405985 0 1 6 4 5 2 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e54 G with r7_10|b7_10
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167127702308385 0 1 6 4 5 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 141182341742625 0 1 6 4 5 9 8 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 435024306960 1 3 2 7 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_1 G r1_6))
                                      · rcases e50 G with r6_10|b6_10
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 130294631104545 0 1 5 4 6 10 11 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_0 G r0_7))
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 92876845350945 0 1 6 10 11 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                            · exact Or.inr (fast10 148803447042625 0 2 3 1 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 167349223839265 0 1 9 8 3 2 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                · exact Or.inr (fast10 167333906236705 0 1 9 3 2 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                            · exact Or.inr (fast10 113490220390945 0 1 9 5 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 167569559007745 0 2 3 6 7 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                    · exact Or.inr (fast10 111276848085025 0 1 9 8 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 167568200061985 0 1 6 2 3 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                · exact Or.inr (fast10 111276563525665 0 1 9 8 10 11 3 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
              · exact Or.inr (fast10 111274157043745 0 1 9 8 10 11 3 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
    · rcases e25 G with r2_9|b2_9
      · rcases e44 G with r5_8|b5_8
        · rcases e27 G with r2_11|b2_11
          · exact Or.inl (fast9 167277256638720 2 9 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11))
          · exact Or.inr (fast10 132668117243425 0 1 7 6 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 113284939927585 0 1 7 6 3 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 113903405128225 0 1 7 6 3 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))

theorem b910_630 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (b0_4 : G.blue 0 4) (r2_5 : G.red 2 5) (r1_5 : G.red 1 5) (r7_8 : G.red 7 8) (b3_6 : G.blue 3 6) (r7_11 : G.red 7 11) (b5_10 : G.blue 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · rcases e38 G with r4_8|b4_8
    · rcases e53 G with r7_9|b7_9
      · rcases e34 G with r3_10|b3_10
        · exact Or.inl (fast9 74081065509120 2 3 10 11 7 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
        · rcases e15 G with r1_7|b1_7
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 275774871585 0 1 7 9 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 151004408643840 2 5 4 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10))
              · rcases e57 G with r8_11|b8_11
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150664855683105 0 1 5 4 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 158846768381985 0 1 5 4 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 517917188880 1 3 2 5 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 150995852067600 1 5 2 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 371919897360 1 5 2 3 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) (r7_1 G r1_7))
                              · rcases e37 G with r4_7|b4_7
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 106134433431585 0 1 5 4 7 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                  · rcases e31 G with r3_7|b3_7
                                    · exact Or.inl (fast9 371852543760 1 5 4 6 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_1 G r1_7))
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 509358719760 1 5 2 3 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                                      · exact Or.inr (fast10 5723486912545 0 1 9 8 10 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 186025326886945 0 1 9 3 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 146458394916385 0 1 9 8 10 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 132164743750945 0 1 9 8 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 96980371662625 0 1 9 8 11 3 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
          · rcases e24 G with r2_8|b2_8
            · rcases e20 G with r2_4|b2_4
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 158765734167585 0 1 5 2 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                · exact Or.inr (fast10 186334270468705 0 2 3 6 7 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 113250579077665 0 1 7 6 3 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
            · exact Or.inr (fast10 8827040323105 0 1 7 6 3 2 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 132148721508385 0 1 9 7 6 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 148657414707745 0 1 9 8 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
  · rcases e10 G with r1_2|b1_2
    · rcases e57 G with r8_11|b8_11
      · rcases e31 G with r3_7|b3_7
        · rcases e53 G with r7_9|b7_9
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 151076816831265 0 1 2 3 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e38 G with r4_8|b4_8
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 654183973665 0 1 2 3 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 158365383082785 0 1 2 3 7 5 4 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 r8_11 (r11_0 G r0_11))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 150664237167120 1 2 3 7 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 r8_11 (r11_10 G) (r10_1 G r1_10))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 92360714760720 1 2 3 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 105850433184000 2 3 7 9 8 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6))
                          · exact Or.inr (fast10 148803514151425 0 2 3 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 132147630990625 0 1 9 6 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 148657414707745 0 1 9 8 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 132148721508385 0 1 9 7 6 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 132148973166625 0 1 9 6 7 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 132310839734785 0 2 3 6 9 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 9238568649505 0 1 2 3 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))

theorem b910_631 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (b0_4 : G.blue 0 4) (r2_5 : G.red 2 5) (r1_5 : G.red 1 5) (b7_8 : G.blue 7 8) (r6_10 : G.red 6 10) (r6_9 : G.red 6 9) (r3_6 : G.red 3 6) (r5_11 : G.red 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · rcases e18 G with r1_10|b1_10
    · exact Or.inl (fast9 74255812657185 0 1 10 11 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 588497839905 0 1 5 4 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
      · rcases e37 G with r4_7|b4_7
        · rcases e4 G with r0_6|b0_6
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 8285095744545 0 1 5 2 3 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 r6_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
            · rcases e44 G with r5_8|b5_8
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 589856796705 0 1 5 4 7 6 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 53365090313505 0 1 11 5 2 3 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 590142047265 0 1 5 2 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_4 r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 7186943311905 0 1 5 4 7 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                      · exact Or.inr (fast10 129967053244705 0 1 9 8 7 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
              · exact Or.inr (fast10 113490225943585 0 1 9 2 3 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 113492799542305 0 1 9 2 3 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 74185091733025 0 1 10 11 3 2 9 8 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_0 G b0_4))
  · rcases e20 G with r2_4|b2_4
    · rcases e9 G with r0_11|b0_11
      · exact Or.inl (fast9 167125888296225 0 1 5 4 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e32 G with r3_8|b3_8
        · exact Or.inl (fast9 130030227759360 2 3 8 9 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
        · rcases e54 G with r7_10|b7_10
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 75866406623265 0 1 5 11 10 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 113548257665280 2 3 6 9 8 11 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_2 G r2_5))
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 148435773834000 1 4 2 3 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5))
                · rcases e42 G with r5_6|b5_6
                  · rcases e45 G with r5_9|b5_9
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 111640216346880 2 3 6 7 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_2 G r2_8))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 6014085177600 2 3 6 7 10 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 287856682785 0 1 8 9 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 57174698518305 0 1 11 10 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e11 G with r1_3|b1_3
                                    · exact Or.inl (fast9 8798082511905 0 1 3 2 4 6 7 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 130087102521600 2 3 6 7 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e51 G with r6_11|b6_11
                                          · rcases e4 G with r0_6|b0_6
                                            · rcases e10 G with r1_2|b1_2
                                              · exact Or.inl (fast9 8248041161505 0 1 2 3 6 7 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_0 G r0_5))
                                              · rcases e33 G with r3_9|b3_9
                                                · exact Or.inl (fast9 8111199900705 0 1 5 2 3 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 r9_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                · rcases e48 G with r6_8|b6_8
                                                  · exact Or.inl (fast9 6959785386240 2 3 6 8 9 10 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4))
                                                  · exact Or.inr (fast10 186197150286625 0 1 2 3 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 95140404277825 0 2 3 1 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 141099993897505 0 1 4 8 9 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 186334555681825 0 1 3 2 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e29 G with r3_5|b3_5
                                    · rcases e44 G with r5_8|b5_8
                                      · rcases e37 G with r4_7|b4_7
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 113610612875520 2 3 5 8 9 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_2 G r2_4))
                                          · rcases e14 G with r1_6|b1_6
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 113251904931105 0 1 6 3 2 11 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_0 G r0_5))
                                              · rcases e51 G with r6_11|b6_11
                                                · rcases e11 G with r1_3|b1_3
                                                  · exact Or.inl (fast9 8798082511905 0 1 3 2 4 6 7 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_0 G r0_5))
                                                  · rcases e8 G with r0_10|b0_10
                                                    · exact Or.inl (fast9 150634824533025 0 1 5 2 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                    · rcases e22 G with r2_6|b2_6
                                                      · rcases e33 G with r3_9|b3_9
                                                        · exact Or.inl (fast9 515456132385 0 1 6 4 2 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                                        · rcases e4 G with r0_6|b0_6
                                                          · rcases e34 G with r3_10|b3_10
                                                            · exact Or.inl (fast9 7698883306785 0 1 5 4 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                            · rcases e18 G with r1_10|b1_10
                                                              · exact Or.inl (fast9 3300838037025 0 1 10 5 3 2 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                                                              · rcases e23 G with r2_7|b2_7
                                                                · exact Or.inl (fast9 148435834520865 0 1 5 3 2 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                                · rcases e48 G with r6_8|b6_8
                                                                  · rcases e41 G with r4_11|b4_11
                                                                    · exact Or.inl (fast9 113251999613985 0 1 5 2 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_4 r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                                    · exact Or.inr (fast10 167633916408865 0 1 3 2 7 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                                                  · exact Or.inr (fast10 186398728533025 0 1 3 2 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                                          · exact Or.inr (fast10 95075979768865 0 1 3 2 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                                      · exact Or.inr (fast10 186398980191265 0 1 3 2 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 92601474656545 0 1 9 10 11 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 148868985559585 0 1 6 7 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 148868935424545 0 1 4 7 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 148867865877025 0 1 4 5 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 186397290092065 0 1 4 5 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 76373119545985 0 2 3 11 10 8 9 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 132164743750945 0 1 9 8 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 148803441367585 0 1 4 5 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 167157531123745 0 1 4 5 6 7 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
          · rcases e12 G with r1_4|b1_4
            · rcases e29 G with r3_5|b3_5
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 9897624425505 0 1 4 2 3 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 620495066145 0 1 4 2 3 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 590143963920 1 4 2 3 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 94558121859105 0 1 4 5 11 10 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 113252253238305 0 1 4 2 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 76308821909760 2 3 5 11 10 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_2 G r2_4))
                                  · rcases e45 G with r5_9|b5_9
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 113546188366080 2 3 5 9 8 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_2 G r2_4))
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 515553580065 0 1 4 2 3 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                        · rcases e10 G with r1_2|b1_2
                                          · rcases e25 G with r2_9|b2_9
                                            · exact Or.inl (fast9 129965803242000 1 2 9 8 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_1 G r1_4))
                                            · exact Or.inr (fast10 132231741859105 0 1 8 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 97266413093665 0 1 2 3 11 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 76447743619585 0 2 3 11 10 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 148659102587425 0 1 9 8 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 131941552837665 0 1 4 2 3 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                              · exact Or.inr (fast10 111276596426785 0 1 9 8 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 94572908265505 0 1 8 3 11 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 186043068339745 0 1 9 8 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 129967062679585 0 1 9 8 7 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
            · rcases e42 G with r5_6|b5_6
              · rcases e39 G with r4_9|b4_9
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 92938854539520 2 3 6 10 11 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                  · exact Or.inr (fast10 148457159629345 0 1 4 5 8 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_7 G b7_8) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 148732033341985 0 1 4 9 8 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 7732640061985 0 1 4 5 6 7 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · rcases e54 G with r7_10|b7_10
      · rcases e14 G with r1_6|b1_6
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167127750300705 0 1 5 2 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 148723536503040 2 3 8 9 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
            · rcases e3 G with r0_5|b0_5
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 113548257656865 0 1 6 9 8 11 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_0 G r0_5))
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 148723536494625 0 1 8 9 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e37 G with r4_7|b4_7
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 111051805857825 0 1 6 7 10 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e24 G with r2_8|b2_8
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 141244354282785 0 1 6 3 2 8 9 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_0 G r0_5))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 111640216346880 2 3 6 7 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_2 G r2_8))
                                · exact Or.inr (fast10 92784186403105 0 1 8 10 11 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 113251904931105 0 1 6 3 2 11 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_0 G r0_5))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 148434163483425 0 1 2 3 6 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                  · rcases e45 G with r5_9|b5_9
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 6078512627745 0 1 6 7 10 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_4 G r4_10) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                      · rcases e59 G with r9_11|b9_11
                                        · exact Or.inl (fast9 130293261729825 0 1 6 7 4 10 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_0 G r0_5))
                                        · rcases e44 G with r5_8|b5_8
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 76486794412065 0 1 5 11 10 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                            · rcases e19 G with r1_11|b1_11
                                              · exact Or.inl (fast9 57174715103265 0 1 11 10 4 6 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_3 G r3_6) (r3_2 G) r2_5 (r5_0 G r0_5))
                                              · rcases e29 G with r3_5|b3_5
                                                · rcases e22 G with r2_6|b2_6
                                                  · rcases e51 G with r6_11|b6_11
                                                    · rcases e11 G with r1_3|b1_3
                                                      · exact Or.inl (fast9 148434163479585 0 1 3 2 6 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                                      · rcases e25 G with r2_9|b2_9
                                                        · exact Or.inl (fast9 130362327179520 2 3 5 4 7 10 11 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_2 G r2_9))
                                                        · rcases e33 G with r3_9|b3_9
                                                          · exact Or.inl (fast9 148641994318080 2 3 9 5 4 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
                                                          · rcases e4 G with r0_6|b0_6
                                                            · rcases e15 G with r1_7|b1_7
                                                              · exact Or.inl (fast9 4399009466145 0 1 7 10 4 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_0 G r0_6))
                                                              · rcases e48 G with r6_8|b6_8
                                                                · rcases e53 G with r7_9|b7_9
                                                                  · exact Or.inl (fast9 6014719229985 0 1 5 4 10 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                                                  · exact Or.inr (fast10 130039530817825 0 1 7 9 8 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
                                                                · exact Or.inr (fast10 123579967113505 0 1 7 6 8 9 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
                                                            · exact Or.inr (fast10 113630238491425 0 1 2 3 9 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                                    · exact Or.inr (fast10 123370084141345 0 1 9 8 7 6 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 76100243859745 0 1 9 11 10 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                                · exact Or.inr (fast10 167843032613665 0 1 2 3 5 4 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 76098238458145 0 1 9 11 10 8 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 95137830683425 0 1 2 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e31 G with r3_7|b3_7
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 75867972728865 0 1 6 11 10 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_0 G r0_5))
                                      · exact Or.inr (fast10 113263740758305 0 1 8 7 6 11 10 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 186042146121505 0 1 9 8 7 3 2 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 148721838237985 0 1 8 9 5 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 186040812262945 0 1 9 8 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e51 G with r6_11|b6_11
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 148435773702945 0 1 2 3 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 7250025403425 0 1 5 2 3 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 148451309413665 0 1 6 8 2 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                    · rcases e46 G with r5_10|b5_10
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 6048447489825 0 1 6 7 10 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                        · rcases e40 G with r4_10|b4_10
                                          · rcases e4 G with r0_6|b0_6
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 5499860051745 0 1 5 4 10 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                                              · exact Or.inr (fast10 111276429309985 0 1 9 8 10 11 3 2 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_4 G b4_7) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 92374445877025 0 1 8 10 11 3 2 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_7 (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 95285997421345 0 1 2 3 11 10 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 185840559407905 0 1 2 3 8 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 95137830683425 0 1 2 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 94590615569185 0 1 2 3 11 10 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                          · exact Or.inr (fast10 176147497702945 0 1 9 8 3 2 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 186042145998625 0 1 9 8 7 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 175935909763105 0 1 8 7 6 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 111274023811105 0 1 9 8 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 129764971677985 0 1 6 7 8 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
      · exact Or.inr (fast10 129967053244705 0 1 9 8 7 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))

theorem b910_632 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (b0_4 : G.blue 0 4) (r2_5 : G.red 2 5) (r1_5 : G.red 1 5) (b7_8 : G.blue 7 8) (r6_10 : G.red 6 10) (r6_9 : G.red 6 9) (r3_6 : G.red 3 6) (b5_11 : G.blue 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e23 G with r2_7|b2_7
  · rcases e28 G with r3_4|b3_4
    · rcases e6 G with r0_8|b0_8
      · exact Or.inl (fast9 588531520545 0 1 5 2 3 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
      · rcases e9 G with r0_11|b0_11
        · exact Or.inl (fast9 167125888422945 0 1 5 2 3 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e26 G with r2_10|b2_10
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 151075560833280 2 5 4 3 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 167127497786640 1 5 4 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 9897621345825 0 1 5 4 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                · rcases e33 G with r3_9|b3_9
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 151115576582400 2 3 4 5 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_2 G r2_10))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 590140884240 1 5 4 3 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 620491986465 0 1 5 4 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 150841204220160 2 3 9 6 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 10120645320960 2 3 9 8 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_2 G r2_10))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 10331665670400 2 3 4 5 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_2 G r2_10))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 7973163774480 1 2 3 9 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5))
                                      · exact Or.inr (fast10 87997028123425 0 1 2 3 11 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 148659102587425 0 1 9 8 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 140962276874785 0 1 9 8 7 6 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 146458392566305 0 1 9 8 10 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e4 G with r0_6|b0_6
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 8798126495265 0 1 5 4 3 2 7 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_10 (r10_6 G r6_10) (r6_0 G r0_6))
                        · exact Or.inr (fast10 148732043211265 0 2 3 9 8 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e37 G with r4_7|b4_7
                          · rcases e39 G with r4_9|b4_9
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 620492117025 0 1 5 2 3 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 590141014800 1 5 2 3 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 151114235523600 1 2 3 4 5 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_9 r9_11 (r11_10 G) (r10_1 G r1_10))
                                    · rcases e55 G with r7_11|b7_11
                                      · exact Or.inl (fast9 150635078234640 1 2 3 4 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 10185387344400 1 2 8 9 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_1 G r1_10))
                                        · exact Or.inr (fast10 148666008093985 0 1 9 3 2 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 148803447046945 0 1 2 3 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 113492805025825 0 1 9 4 5 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 140962176604705 0 1 9 8 7 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 76384282096225 0 2 3 11 10 1 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 140962276874785 0 1 9 8 7 6 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 146458394916385 0 1 9 8 10 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 140962178954785 0 1 9 8 7 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))

theorem b910_633 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r5_7 : G.red 5 7) (b0_4 : G.blue 0 4) (r2_5 : G.red 2 5) (r1_5 : G.red 1 5) (b7_8 : G.blue 7 8) (r6_10 : G.red 6 10) (r6_9 : G.red 6 9) (b3_6 : G.blue 3 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e59 G with r9_11|b9_11
  · rcases e40 G with r4_10|b4_10
    · rcases e55 G with r7_11|b7_11
      · rcases e32 G with r3_8|b3_8
        · exact Or.inl (fast9 130032375701760 2 3 8 9 6 10 11 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_2 G r2_5))
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 123735410737185 0 1 5 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 128133456134400 2 5 4 10 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
            · rcases e15 G with r1_7|b1_7
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 146855504904225 0 1 5 4 10 6 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_9 G r9_11) (r9_0 G r0_9))
                · rcases e26 G with r2_10|b2_10
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 7697742600225 0 1 5 7 6 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 92949117403920 1 5 2 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 113595847295760 1 5 2 3 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 111534264157200 1 4 5 2 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e47 G with r5_11|b5_11
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 113594176899105 0 1 7 6 9 11 10 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_0 G r0_5))
                                · exact Or.inr (fast10 508226515585 0 2 3 6 7 8 9 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_1 G b1_9) b1_4 (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 88689049034785 0 1 4 5 11 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 5525345638945 0 1 4 5 10 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 150857874176545 0 1 9 8 7 6 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
              · rcases e44 G with r5_8|b5_8
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 74184127545600 2 4 10 11 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167486648942625 0 1 5 8 9 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 186334270468705 0 2 3 6 7 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 113284939927585 0 1 7 6 3 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 111276026010145 0 1 9 8 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 150857874829345 0 1 9 8 7 6 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
  · exact Or.inr (fast10 76100243855905 0 1 9 11 10 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))

theorem b910_634 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (b5_7 : G.blue 5 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e50 G with r6_10|b6_10
    · rcases e15 G with r1_7|b1_7
      · rcases e47 G with r5_11|b5_11
        · rcases e30 G with r3_6|b3_6
          · rcases e39 G with r4_9|b4_9
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 580693612065 0 1 7 6 3 2 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
              · rcases e14 G with r1_6|b1_6
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 74185130246160 1 6 10 11 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 140738368722465 0 1 7 6 3 2 5 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_11 (r11_4 G r4_11) (r4_0 G r0_4))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 150633973174305 0 1 7 6 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 111274022697505 0 1 9 8 10 11 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                        · exact Or.inr (fast10 169549477480225 0 1 9 8 7 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 140962175621665 0 1 9 8 7 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · rcases e21 G with r2_5|b2_5
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 140738368722465 0 1 7 6 3 2 5 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_11 (r11_4 G r4_11) (r4_0 G r0_4))
                    · exact Or.inr (fast10 131981179750945 0 1 6 7 5 4 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_0 G b0_2))
                  · exact Or.inr (fast10 132668087887120 1 6 7 5 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
            · rcases e54 G with r7_10|b7_10
              · rcases e22 G with r2_6|b2_6
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 129742464955425 0 1 3 2 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 4398944708385 0 1 7 10 6 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                    · exact Or.inr (fast10 76373118433825 0 1 3 11 10 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                · exact Or.inr (fast10 57610988888320 2 3 11 10 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6))
              · exact Or.inr (fast10 148641844337185 0 1 9 4 5 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · rcases e38 G with r4_8|b4_8
            · rcases e3 G with r0_5|b0_5
              · rcases e23 G with r2_7|b2_7
                · rcases e12 G with r1_4|b1_4
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 6598002496545 0 1 7 2 3 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 141245176676385 0 1 7 6 4 8 9 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_0 G r0_5))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 111085916454945 0 1 7 6 10 11 4 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_5 G r5_8) (r5_0 G r0_5))
                          · rcases e14 G with r1_6|b1_6
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 140738622350625 0 1 6 7 2 3 4 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 r4_11 (r11_5 G r5_11) (r5_0 G r0_5))
                              · exact Or.inr (fast10 76098238454305 0 1 9 11 10 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 141245423852065 0 1 6 7 5 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 70576922532385 0 1 9 11 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 132668405735440 1 4 5 7 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                · exact Or.inr (fast10 111276562872865 0 1 9 8 10 11 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
              · exact Or.inr (fast10 111276573356065 0 1 9 8 10 11 3 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
            · exact Or.inr (fast10 225358223905 0 1 9 8 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
        · rcases e31 G with r3_7|b3_7
          · rcases e22 G with r2_6|b2_6
            · rcases e40 G with r4_10|b4_10
              · rcases e48 G with r6_8|b6_8
                · rcases e28 G with r3_4|b3_4
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 443321763105 0 1 7 3 2 9 8 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_0 G r0_4))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 113250654504225 0 1 7 3 2 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 516359012385 0 1 7 3 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 132376060035105 0 1 7 6 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167126673868065 0 1 7 3 2 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 516302652705 0 1 7 3 2 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 148434976326945 0 1 7 3 2 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 140945062861345 0 1 9 6 7 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 148666002545185 0 1 9 5 4 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 148434976326945 0 1 7 3 2 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                        · exact Or.inr (fast10 105761867256865 0 1 9 2 3 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 140962528533025 0 1 9 8 6 7 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 146458392566305 0 1 9 8 10 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 111276318525985 0 1 9 8 10 11 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
          · exact Or.inr (fast10 111276167567905 0 1 9 8 10 11 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · rcases e45 G with r5_9|b5_9
        · rcases e20 G with r2_4|b2_4
          · rcases e47 G with r5_11|b5_11
            · rcases e38 G with r4_8|b4_8
              · rcases e49 G with r6_9|b6_9
                · rcases e4 G with r0_6|b0_6
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 113537600528640 2 3 8 9 5 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_2 G r2_4))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 113537617231905 0 1 8 9 5 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 132285872021760 2 3 7 6 9 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 131941552960545 0 1 3 2 4 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 74247256277025 0 1 10 11 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 132302330077440 2 3 4 8 9 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 92874430021665 0 1 6 10 11 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 132668088213520 1 6 7 5 4 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 111276311214625 0 1 9 8 10 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 92874430021665 0 1 6 10 11 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                        · exact Or.inr (fast10 7732070881825 0 1 6 7 5 4 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 76375692161665 0 2 3 11 10 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 148804309391905 0 1 7 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 148460649421345 0 1 7 5 4 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · rcases e31 G with r3_7|b3_7
              · rcases e48 G with r6_8|b6_8
                · rcases e33 G with r3_9|b3_9
                  · rcases e22 G with r2_6|b2_6
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 493997352225 0 1 8 6 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 129983045771520 2 3 9 5 4 10 11 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_2 G r2_6))
                          · rcases e4 G with r0_6|b0_6
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 57176903480865 0 1 11 10 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 3814082241825 0 1 10 4 2 3 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 167495252198145 0 4 2 3 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 378114884385 0 1 2 3 9 5 4 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_0 G r0_6))
                                      · rcases e27 G with r2_11|b2_11
                                        · exact Or.inl (fast9 132216427533825 0 4 5 9 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                        · rcases e29 G with r3_5|b3_5
                                          · rcases e59 G with r9_11|b9_11
                                            · exact Or.inl (fast9 132375341441280 2 3 5 4 8 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                                            · rcases e52 G with r7_8|b7_8
                                              · exact Or.inl (fast9 444685501185 0 4 2 3 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                              · rcases e28 G with r3_4|b3_4
                                                · rcases e12 G with r1_4|b1_4
                                                  · exact Or.inl (fast9 515553580065 0 1 4 2 3 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                                  · exact Or.inr (fast10 141245641103905 0 1 4 5 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                                · exact Or.inr (fast10 176576581157665 0 1 2 3 4 5 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 b7_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                          · rcases e49 G with r6_9|b6_9
                                            · rcases e51 G with r6_11|b6_11
                                              · rcases e53 G with r7_9|b7_9
                                                · exact Or.inl (fast9 148709909602560 2 3 7 9 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
                                                · exact Or.inr (fast10 186334477042465 0 1 2 3 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 92373849774625 0 1 8 10 11 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 176512004277025 0 1 2 3 5 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 148460649421345 0 1 7 5 4 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 76375692161665 0 2 3 11 10 8 9 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 146458392566305 0 1 9 8 10 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 111276318525985 0 1 9 8 10 11 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                  · exact Or.inr (fast10 95138630113825 0 1 7 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 140962528533025 0 1 9 8 6 7 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 111276167567905 0 1 9 8 10 11 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 132667785110800 1 7 5 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
        · exact Or.inr (fast10 148804246477345 0 1 7 5 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · rcases e20 G with r2_4|b2_4
      · rcases e52 G with r7_8|b7_8
        · rcases e45 G with r5_9|b5_9
          · rcases e55 G with r7_11|b7_11
            · rcases e29 G with r3_5|b3_5
              · rcases e12 G with r1_4|b1_4
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 444685501200 1 4 2 3 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 132239362433280 2 3 5 9 8 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4))
                    · exact Or.inr (fast10 148435199498785 0 1 6 7 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 148435517020705 0 1 4 5 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 5722884577825 0 1 9 8 10 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 146460364544545 0 1 9 8 10 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 148641675254305 0 1 9 5 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 148658850929185 0 1 9 8 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 5722885130785 0 1 9 8 10 6 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
  · rcases e48 G with r6_8|b6_8
    · rcases e51 G with r6_11|b6_11
      · rcases e21 G with r2_5|b2_5
        · rcases e31 G with r3_7|b3_7
          · rcases e53 G with r7_9|b7_9
            · rcases e13 G with r1_5|b1_5
              · rcases e50 G with r6_10|b6_10
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 123442570993920 2 3 7 9 8 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 517160850465 0 1 5 2 3 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                    · exact Or.inr (fast10 111276605243425 0 1 9 8 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e33 G with r3_9|b3_9
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 370568344080 1 2 3 7 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                    · exact Or.inr (fast10 94560275022625 0 1 2 3 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 94766433452065 0 1 9 3 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 76373118562945 0 2 3 11 10 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 76375266046465 0 2 3 11 10 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 111276170309665 0 1 9 8 10 11 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 111274022828065 0 1 9 8 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 111276287721505 0 1 9 8 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 75894347149825 0 2 3 11 10 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))

theorem b910_635 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (r0_11 : G.red 0 11) (b2_5 : G.blue 2 5) (b3_4 : G.blue 3 4) (r7_9 : G.red 7 9) (b5_6 : G.blue 5 6) (r1_7 : G.red 1 7) (b2_4 : G.blue 2 4) (r7_10 : G.red 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · exact Or.inl (fast9 163162317944865 0 1 7 10 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
  · rcases e52 G with r7_8|b7_8
    · rcases e10 G with r1_2|b1_2
      · exact Or.inl (fast9 167501040206625 0 1 2 3 9 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 167501043597345 0 1 5 4 9 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e16 G with r1_8|b1_8
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 167487350007585 0 1 7 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 167497016819745 0 1 5 3 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e48 G with r6_8|b6_8
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 167560431562785 0 1 7 6 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e7 G with r0_9|b0_9
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 95212717473825 0 1 5 4 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 6152124629025 0 1 5 4 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 167568954381345 0 1 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 167432152952865 0 1 3 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 92361534618145 0 1 3 10 11 4 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 167149225377825 0 1 5 4 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 76592159679265 0 1 2 11 10 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 111737995608865 0 1 2 3 10 11 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 75869146538785 0 1 2 11 10 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_3 G b3_10) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e4 G with r0_6|b0_6
                  · rcases e59 G with r9_11|b9_11
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 164408667144225 0 1 5 4 10 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_7 G r7_10) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 92786477002785 0 1 8 10 11 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 78436994383905 0 1 5 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 169759463645440 2 3 7 6 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 167569494638625 0 1 5 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 169906057519360 2 3 5 4 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 167569494638625 0 1 5 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e19 G with r1_11|b1_11
                        · rcases e35 G with r3_11|b3_11
                          · rcases e7 G with r0_9|b0_9
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 158618880083745 0 1 8 9 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 167561441574945 0 1 5 4 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 92876791898145 0 1 5 10 11 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 518237078305 0 1 2 3 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 76454887359265 0 1 2 11 10 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                            · exact Or.inr (fast10 727868392225 0 1 2 3 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 92361568314145 0 1 2 10 11 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 53365143196705 0 1 11 2 3 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                      · exact Or.inr (fast10 3887119946785 0 1 10 2 3 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
          · rcases e50 G with r6_10|b6_10
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 167471096021025 0 1 5 3 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e49 G with r6_9|b6_9
                · rcases e5 G with r0_7|b0_7
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 167148973719585 0 1 5 4 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 95110175158305 0 1 5 4 11 10 3 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_7 G r7_9) (r7_0 G r0_7))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 167539245084705 0 1 5 7 6 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 289751276065 0 1 8 9 4 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 167413536881185 0 1 8 9 4 5 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                  · exact Or.inr (fast10 290606904865 0 1 8 9 4 2 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_5 b5_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 167569494638625 0 1 5 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 289499617825 0 1 8 9 4 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 167413654293025 0 1 8 9 4 5 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
    · rcases e17 G with r1_9|b1_9
      · rcases e59 G with r9_11|b9_11
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 167333905581345 0 1 9 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 167561441574945 0 1 5 4 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e11 G with r1_3|b1_3
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 167569558351905 0 1 3 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 167569491244065 0 1 3 2 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e46 G with r5_10|b5_10
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 167401995251745 0 1 3 9 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 167432152952865 0 1 3 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 165223104786465 0 1 3 9 8 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 167561438180385 0 1 3 2 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 7972911132705 0 1 3 9 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 167471096266785 0 1 5 4 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 164378968077345 0 1 3 2 10 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
                                        · rcases e19 G with r1_11|b1_11
                                          · rcases e10 G with r1_2|b1_2
                                            · exact Or.inl (fast9 167471092876065 0 1 2 3 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e8 G with r0_10|b0_10
                                              · rcases e29 G with r3_5|b3_5
                                                · exact Or.inl (fast9 167471096021025 0 1 5 3 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                                                · exact Or.inr (fast10 654820655905 0 1 2 3 5 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 169356550488865 0 1 2 3 6 7 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_4 G b4_8) b4_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 53431373550625 0 1 11 2 3 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 7973764411425 0 1 3 9 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e25 G with r2_9|b2_9
                                        · exact Or.inl (fast9 167469372552225 0 1 3 2 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e19 G with r1_11|b1_11
                                          · rcases e14 G with r1_6|b1_6
                                            · exact Or.inl (fast9 167470496612385 0 1 6 7 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e8 G with r0_10|b0_10
                                              · rcases e6 G with r0_8|b0_8
                                                · exact Or.inl (fast9 167342400340065 0 8 9 4 5 1 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                                · exact Or.inr (fast10 93020452452385 0 1 6 10 11 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 169767223182625 0 1 6 3 2 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 53294538184225 0 1 11 4 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                    · rcases e19 G with r1_11|b1_11
                                      · rcases e16 G with r1_8|b1_8
                                        · rcases e12 G with r1_4|b1_4
                                          · rcases e47 G with r5_11|b5_11
                                            · rcases e4 G with r0_6|b0_6
                                              · exact Or.inl (fast9 6006667149345 0 1 4 5 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                              · rcases e10 G with r1_2|b1_2
                                                · exact Or.inl (fast9 166395631387425 0 1 2 3 9 8 10 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_5 G r5_10) r5_11 (r11_0 G r0_11))
                                                · rcases e6 G with r0_8|b0_8
                                                  · exact Or.inl (fast9 95148293947425 0 1 4 5 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_0 G r0_8))
                                                  · exact Or.inr (fast10 113295197815585 0 1 2 3 4 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_0 G b0_8))
                                            · exact Or.inr (fast10 167423858909440 2 3 4 9 8 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5))
                                          · exact Or.inr (fast10 167423848417825 0 1 4 9 8 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 129756415171105 0 1 8 7 6 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 53147938888225 0 1 11 4 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 73695062497825 0 1 10 11 4 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 8068250468385 0 1 5 4 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                          · rcases e35 G with r3_11|b3_11
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 163162317948705 0 1 7 10 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 185968955449600 2 9 8 7 6 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
                            · exact Or.inr (fast10 75903252509185 0 2 3 11 10 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 186115554484480 2 3 4 9 8 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_2 G b2_11))
                    · exact Or.inr (fast10 186398984577280 2 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
              · rcases e7 G with r0_9|b0_9
                · rcases e6 G with r0_8|b0_8
                  · rcases e45 G with r5_9|b5_9
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 167569494638625 0 1 5 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 95148292964385 0 1 5 4 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 167568993157185 0 6 7 1 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 167342400340065 0 8 9 4 5 1 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5) r1_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 517985416225 0 1 3 2 5 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 95073564439585 0 1 3 2 11 10 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 444685629985 0 1 3 4 5 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 164378971471905 0 1 5 4 10 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 94601076093985 0 1 3 2 11 10 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 94603500270625 0 1 3 2 11 10 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 728121029665 0 1 3 2 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e40 G with r4_10|b4_10
          · rcases e34 G with r3_10|b3_10
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 167333905581345 0 1 9 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 5980896387105 0 1 5 4 10 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                · rcases e16 G with r1_8|b1_8
                  · rcases e3 G with r0_5|b0_5
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 167569493524545 0 5 4 1 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 106071096247585 0 1 4 3 2 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 106071098344705 0 5 4 3 2 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 88248870794785 0 1 8 9 11 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_0 G b0_6))
            · exact Or.inr (fast10 74038670598400 2 3 10 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
          · exact Or.inr (fast10 92803667534080 2 3 4 10 11 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5))
      · exact Or.inr (fast10 224789043745 0 1 9 8 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_636 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (r0_11 : G.red 0 11) (b2_5 : G.blue 2 5) (b3_4 : G.blue 3 4) (r7_9 : G.red 7 9) (b5_6 : G.blue 5 6) (r1_7 : G.red 1 7) (b2_4 : G.blue 2 4) (b7_10 : G.blue 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · rcases e59 G with r9_11|b9_11
    · rcases e19 G with r1_11|b1_11
      · rcases e22 G with r2_6|b2_6
        · exact Or.inl (fast9 158546402493825 0 8 9 3 2 6 7 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7) r1_11 (r11_0 G r0_11))
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 167569021489185 0 1 7 6 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 167569494638625 0 1 5 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e35 G with r3_11|b3_11
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 164334042120225 0 1 5 4 10 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 167568954381345 0 1 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 164334911127585 0 1 7 6 10 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 132255738888225 0 1 7 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 132324519862305 0 1 7 6 9 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 167431521042465 0 1 7 9 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e17 G with r1_9|b1_9
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 132324771520545 0 1 6 7 9 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 92852906975265 0 1 8 10 11 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 132254931113505 0 1 5 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                          · rcases e25 G with r2_9|b2_9
                                            · exact Or.inl (fast9 167568152216865 0 1 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                            · exact Or.inr (fast10 111640209655585 0 1 6 7 10 11 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 111051807365665 0 1 6 7 10 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 3742074706465 0 1 10 7 6 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 129949940357665 0 1 9 6 7 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 7986039265825 0 1 8 9 6 7 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e48 G with r6_8|b6_8
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 158709359592225 0 1 2 3 9 7 6 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_11 (r11_0 G r0_11))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 151067757146145 0 1 7 6 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 158901777495585 0 1 7 6 8 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 11358450418465 0 1 2 8 9 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 88549344179745 0 1 5 4 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 186189101605120 2 3 4 5 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                          · exact Or.inr (fast10 76520876089600 2 3 4 11 10 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
                      · exact Or.inr (fast10 132313350611200 2 3 4 5 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6))
              · rcases e14 G with r1_6|b1_6
                · rcases e11 G with r1_3|b1_3
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 167569491244065 0 1 3 2 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e45 G with r5_9|b5_9
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 167430715748385 0 1 3 9 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 9179475935265 0 1 6 7 9 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 9179469211425 0 1 6 7 9 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 132254933594145 0 1 3 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 167432404611105 0 1 3 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_6 G r6_9) (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e17 G with r1_9|b1_9
                                    · rcases e25 G with r2_9|b2_9
                                      · rcases e39 G with r4_9|b4_9
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 132323650831905 0 1 5 4 9 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                          · rcases e58 G with r9_10|b9_10
                                            · rcases e3 G with r0_5|b0_5
                                              · exact Or.inl (fast9 167568151168305 0 5 1 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_1 G r1_5) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e18 G with r1_10|b1_10
                                                · rcases e10 G with r1_2|b1_2
                                                  · rcases e31 G with r3_7|b3_7
                                                    · exact Or.inl (fast9 9317226922785 0 1 2 3 7 6 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                    · rcases e12 G with r1_4|b1_4
                                                      · rcases e48 G with r6_8|b6_8
                                                        · exact Or.inl (fast9 167499530257185 0 1 2 3 9 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_6 G r6_9) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                                        · exact Or.inr (fast10 75902401196545 0 2 3 11 10 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                                      · exact Or.inr (fast10 113252006843425 0 1 4 2 3 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 113252006970145 0 1 2 3 4 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 3334885430305 0 1 10 2 3 6 7 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                            · exact Or.inr (fast10 186398984577280 2 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                                        · exact Or.inr (fast10 57619295576320 2 3 11 10 4 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5))
                                      · exact Or.inr (fast10 113977749479680 2 3 6 5 4 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_2 G b2_9))
                                    · exact Or.inr (fast10 10121214495265 0 1 9 8 4 5 6 7 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_0 G b0_2))
                            · exact Or.inr (fast10 57691454644480 2 3 11 10 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 167431515428385 0 1 7 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 57837481304320 2 3 11 10 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8))
                  · exact Or.inr (fast10 75868040346145 0 1 3 11 10 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                · exact Or.inr (fast10 148435735255585 0 1 6 5 4 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_7 b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 57176055388705 0 1 11 10 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
    · rcases e24 G with r2_8|b2_8
      · exact Or.inl (fast9 167431515428385 0 1 7 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_0 G r0_11))
      · exact Or.inr (fast10 149097193611520 2 3 4 5 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
  · rcases e59 G with r9_11|b9_11
    · rcases e11 G with r1_3|b1_3
      · rcases e57 G with r8_11|b8_11
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 158846764987425 0 1 3 2 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_0 G r0_11))
          · rcases e39 G with r4_9|b4_9
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 158707634956065 0 1 5 4 9 3 2 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_8 r8_11 (r11_0 G r0_11))
              · rcases e19 G with r1_11|b1_11
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 167469368239905 0 1 5 4 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 167432152952865 0 1 3 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 158743342298145 0 1 3 2 7 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 158743409405985 0 1 3 6 7 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 167471096266785 0 1 5 4 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 80779750551585 0 1 3 11 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 130038733811745 0 1 3 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 113294949110785 0 4 5 2 3 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_0 G b0_8))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 167430716731425 0 1 3 9 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e17 G with r1_9|b1_9
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 130041277251600 1 5 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                                    · exact Or.inr (fast10 169335397307905 0 8 5 4 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 11218614445345 0 1 9 8 2 3 4 5 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_6 b6_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 113294951330305 0 2 3 4 5 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 57218997651745 0 1 11 10 7 6 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_0 G b0_8))
            · rcases e27 G with r2_11|b2_11
              · rcases e18 G with r1_10|b1_10
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 167569558351905 0 1 3 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 158743336876065 0 1 5 4 7 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 88470034854945 0 1 3 2 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 165223902246945 0 1 7 9 8 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 5060922192385 0 2 3 10 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 57176088812065 0 1 11 10 7 4 5 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 111713231307265 0 2 6 7 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 3961118029345 0 1 10 7 6 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 57837480313345 0 2 11 10 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 167170702324225 0 2 3 4 5 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
      · rcases e27 G with r2_11|b2_11
        · rcases e58 G with r9_10|b9_10
          · rcases e57 G with r8_11|b8_11
            · rcases e49 G with r6_9|b6_9
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 158763469535265 0 1 5 4 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                · rcases e35 G with r3_11|b3_11
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 167470237247265 0 1 7 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 5542244856865 0 1 3 2 10 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 75868040346145 0 1 3 11 10 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
              · rcases e41 G with r4_11|b4_11
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 163161515784225 0 1 5 10 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 7260513252385 0 1 3 2 5 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 95221438492705 0 1 3 4 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 167170697147425 0 1 3 2 4 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
          · exact Or.inr (fast10 9459498038305 0 1 3 2 4 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 167127752653345 0 1 3 4 5 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
    · exact Or.inr (fast10 149097189487105 0 2 3 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))

theorem b910_637 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (r0_11 : G.red 0 11) (b2_5 : G.blue 2 5) (b3_4 : G.blue 3 4) (r7_9 : G.red 7 9) (b5_6 : G.blue 5 6) (b1_7 : G.blue 1 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e35 G with r3_11|b3_11
  · rcases e39 G with r4_9|b4_9
    · rcases e50 G with r6_10|b6_10
      · exact Or.inl (fast9 167471096266785 0 1 5 4 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e55 G with r7_11|b7_11
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 132323650854945 0 1 5 4 9 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
          · rcases e25 G with r2_9|b2_9
            · rcases e45 G with r5_9|b5_9
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 123491201605665 0 1 5 4 9 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 123422481016080 1 5 4 9 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 167469368243745 0 1 5 4 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 158763469539105 0 1 5 4 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 5541389231905 0 1 7 6 10 3 2 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_0 G b0_8))
              · exact Or.inr (fast10 662306121505 0 1 7 6 4 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 662303045665 0 1 7 6 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 75867216189985 0 1 7 11 10 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
    · rcases e44 G with r5_8|b5_8
      · rcases e6 G with r0_8|b0_8
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (fast9 131980053472545 0 1 5 4 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 167488275873825 0 1 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e55 G with r7_11|b7_11
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 164334042120225 0 1 5 4 10 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                · rcases e1 G with r0_3|b0_3
                  · rcases e47 G with r5_11|b5_11
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 132324771520545 0 1 6 7 9 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 362508490785 0 1 5 8 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 158692719747105 0 1 5 8 9 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 70812471171105 0 1 5 11 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_7 G r7_11) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 95137824018465 0 1 5 4 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                              · exact Or.inr (fast10 111639957801505 0 1 7 6 10 11 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                    · exact Or.inr (fast10 113250575882785 0 1 7 6 5 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e48 G with r6_8|b6_8
                      · rcases e47 G with r5_11|b5_11
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 167157278441505 0 1 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 158756285478945 0 1 8 6 7 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 289499621665 0 1 8 9 4 7 6 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 129743253252385 0 1 7 6 4 10 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 434673002785 0 1 7 6 8 9 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 148434947844385 0 1 7 6 5 4 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 75867216189985 0 1 7 11 10 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 662303176225 0 1 7 6 5 2 3 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 507684362785 0 1 7 6 5 8 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
  · rcases e50 G with r6_10|b6_10
    · rcases e40 G with r4_10|b4_10
      · rcases e59 G with r9_11|b9_11
        · exact Or.inl (fast9 164378971471905 0 1 5 4 10 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 6087951777825 0 1 5 4 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
          · exact Or.inr (fast10 141399791007265 0 1 7 6 5 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 148434947840545 0 1 7 6 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 111051556813345 0 1 7 6 10 11 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))

theorem b910_638 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (r0_11 : G.red 0 11) (b2_5 : G.blue 2 5) (b3_4 : G.blue 3 4) (b7_9 : G.blue 7 9) (r8_11 : G.red 8 11) (r1_10 : G.red 1 10) (_b2_4 : G.blue 2 4) (r1_6 : G.red 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e23 G with r2_7|b2_7
  · exact Or.inl (fast9 158846194574625 0 1 6 7 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_0 G r0_11))
  · rcases e31 G with r3_7|b3_7
    · exact Or.inl (fast9 167569273147425 0 1 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e22 G with r2_6|b2_6
      · exact Or.inl (fast9 167568199406625 0 1 6 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e44 G with r5_8|b5_8
        · rcases e46 G with r5_10|b5_10
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 167156962885665 0 1 6 7 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 167495192297505 0 1 6 3 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 167495141966625 0 1 2 3 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e6 G with r0_8|b0_8
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 163161515784225 0 1 5 10 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                    · rcases e38 G with r4_8|b4_8
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 163862723100705 0 1 6 7 10 5 4 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) r4_8 r8_11 (r11_0 G r0_11))
                        · rcases e59 G with r9_11|b9_11
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 158910624694305 0 1 6 7 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 130313606172705 0 1 5 4 8 10 11 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_0 G r0_3))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 163307597463585 0 1 6 10 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 75868291048225 0 1 2 11 10 6 7 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e7 G with r0_9|b0_9
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 93003225007905 0 1 5 10 11 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 149097191522560 2 5 4 3 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8))
                              · exact Or.inr (fast10 167814942245665 0 1 2 3 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                            · exact Or.inr (fast10 289215642145 0 1 8 9 7 6 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                      · rcases e54 G with r7_10|b7_10
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 164343752712225 0 1 6 7 10 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_3 G r3_10) r3_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 186179972727040 2 5 4 8 9 7 6 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_2 G b2_11))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 113546109714465 0 1 6 9 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e29 G with r3_5|b3_5
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 167569309827105 0 1 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 167568203599905 0 1 6 5 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_3 G r3_5) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 186326473580800 2 3 6 5 4 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_2 G b2_11))
                                · exact Or.inr (fast10 75868040495905 0 1 2 11 10 7 6 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 130332125446945 0 1 2 3 7 10 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e2 G with r0_4|b0_4
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 113546059395105 0 1 3 9 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                · exact Or.inr (fast10 443800893985 0 1 3 6 7 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                              · exact Or.inr (fast10 76456441545505 0 1 2 11 10 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                            · exact Or.inr (fast10 57176057477665 0 1 11 10 7 6 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                  · exact Or.inr (fast10 663694435105 0 1 2 5 4 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e19 G with r1_11|b1_11
            · rcases e51 G with r6_11|b6_11
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 167156962885665 0 1 6 7 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e35 G with r3_11|b3_11
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 158837609889825 0 1 6 7 5 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 70811185139745 0 1 6 11 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 164335162785825 0 1 6 7 10 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e6 G with r0_8|b0_8
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 141119743878945 0 1 5 4 9 3 2 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 164334042120225 0 1 5 4 10 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 123508632870945 0 1 5 8 9 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e55 G with r7_11|b7_11
                                      · exact Or.inl (fast9 88550464845345 0 1 6 7 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e17 G with r1_9|b1_9
                                        · rcases e12 G with r1_4|b1_4
                                          · exact Or.inl (fast9 158763470518305 0 1 4 5 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                                          · rcases e4 G with r0_6|b0_6
                                            · exact Or.inl (fast9 141098419775265 0 1 5 8 9 3 2 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                            · exact Or.inr (fast10 148436659946785 0 1 4 3 2 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 129950683535905 0 1 9 4 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                              · rcases e59 G with r9_11|b9_11
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 123435365717520 1 5 8 9 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                                  · exact Or.inr (fast10 130405950042625 0 2 3 4 5 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 149097110843905 0 2 3 4 5 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 6886182656545 0 1 8 9 7 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e6 G with r0_8|b0_8
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 164335162785825 0 1 6 7 10 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                              · rcases e17 G with r1_9|b1_9
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 123508632870945 0 1 5 8 9 3 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 167422126927905 0 1 3 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 167430716731425 0 1 3 9 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e15 G with r1_7|b1_7
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 167486547846945 0 1 5 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e10 G with r1_2|b1_2
                                              · exact Or.inl (fast9 158546436048225 0 8 9 3 2 1 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_1 G r1_2) r1_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                              · rcases e4 G with r0_6|b0_6
                                                · exact Or.inl (fast9 167568987934785 0 6 7 1 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_3 r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                                · exact Or.inr (fast10 75868892791585 0 1 2 11 10 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_0 G b0_6))
                                          · rcases e32 G with r3_8|b3_8
                                            · rcases e52 G with r7_8|b7_8
                                              · rcases e26 G with r2_10|b2_10
                                                · exact Or.inl (fast9 163855015621665 0 1 3 2 10 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                                                · rcases e1 G with r0_3|b0_3
                                                  · exact Or.inl (fast9 74248794181665 0 1 10 11 6 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                                  · exact Or.inr (fast10 113250579096865 0 1 7 6 2 11 10 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                                              · exact Or.inr (fast10 167487357717025 0 1 7 8 9 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 150930251736865 0 1 7 9 8 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 94560843215905 0 1 3 2 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 132148637619745 0 1 9 7 3 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 57838300168705 0 2 11 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 132230510413345 0 1 8 9 7 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e11 G with r1_3|b1_3
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 158628046712865 0 1 3 9 8 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e48 G with r6_8|b6_8
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 130041274970145 0 1 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · rcases e58 G with r9_10|b9_10
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 98436456133665 0 1 3 2 11 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) r6_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 10466839721505 0 1 4 5 8 2 3 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 57838300176640 2 3 11 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
                                · rcases e16 G with r1_8|b1_8
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 150931173814305 0 1 3 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 57546027639040 2 3 11 10 9 8 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6))
                                  · exact Or.inr (fast10 148723181066785 0 1 8 9 7 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 57830247112960 2 3 11 10 5 4 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e10 G with r1_2|b1_2
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 130041274970640 1 2 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                                · exact Or.inr (fast10 169325701203745 0 1 7 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 169326774944545 0 1 2 5 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 11284231255585 0 1 8 9 7 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 75868859218465 0 1 3 11 10 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                    · exact Or.inr (fast10 111052977306145 0 1 4 5 10 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
              · rcases e38 G with r4_8|b4_8
                · rcases e7 G with r0_9|b0_9
                  · rcases e11 G with r1_3|b1_3
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 7237023336225 0 1 5 4 8 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 158763469535265 0 1 5 4 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 167568152350785 0 4 5 1 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e24 G with r2_8|b2_8
                              · rcases e15 G with r1_7|b1_7
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 167156962885665 0 1 6 7 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 167147249021985 0 1 3 2 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 158900908488225 0 1 5 4 8 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_11 (r11_0 G r0_11))
                                      · rcases e17 G with r1_9|b1_9
                                        · rcases e6 G with r0_8|b0_8
                                          · rcases e48 G with r6_8|b6_8
                                            · rcases e54 G with r7_10|b7_10
                                              · exact Or.inl (fast9 167149221983265 0 1 3 2 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e32 G with r3_8|b3_8
                                                · rcases e43 G with r5_7|b5_7
                                                  · exact Or.inl (fast9 645405902625 0 1 5 7 6 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_0 G r0_9))
                                                  · rcases e10 G with r1_2|b1_2
                                                    · rcases e41 G with r4_11|b4_11
                                                      · exact Or.inl (fast9 158699049468705 0 1 2 3 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_0 G r0_11))
                                                      · rcases e55 G with r7_11|b7_11
                                                        · exact Or.inl (fast9 158701306528545 0 1 2 3 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                                                        · rcases e50 G with r6_10|b6_10
                                                          · exact Or.inl (fast9 167495252067105 0 1 2 3 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                                                          · rcases e52 G with r7_8|b7_8
                                                            · rcases e34 G with r3_10|b3_10
                                                              · exact Or.inl (fast9 167147245696545 0 1 5 4 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                              · rcases e12 G with r1_4|b1_4
                                                                · rcases e42 G with r5_6|b5_6
                                                                  · exact Or.inl (fast9 650238984225 0 1 4 5 6 7 8 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_3 G r3_8) r3_9 (r9_0 G r0_9))
                                                                  · exact Or.inr (fast10 92773316964865 0 2 3 10 11 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                                                · exact Or.inr (fast10 131942842604065 0 1 4 5 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                                            · exact Or.inr (fast10 132376270877185 0 2 3 7 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                                    · exact Or.inr (fast10 131942848283425 0 1 2 3 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 150995598979585 0 2 3 8 9 7 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 151141057442305 0 2 3 7 6 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 111714364568065 0 2 3 4 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 132148637619745 0 1 9 7 3 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 131942311413025 0 1 7 3 2 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 132230611075585 0 2 8 9 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 132230510413345 0 1 8 9 7 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 129744927734305 0 1 3 4 5 10 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                  · exact Or.inr (fast10 130432122499585 0 2 3 4 5 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_0 G b0_9))
                · exact Or.inr (fast10 150995609002240 2 3 4 8 9 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5))
            · exact Or.inr (fast10 57176908790305 0 1 11 10 5 4 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
        · rcases e40 G with r4_10|b4_10
          · rcases e11 G with r1_3|b1_3
            · rcases e50 G with r6_10|b6_10
              · rcases e17 G with r1_9|b1_9
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 166061745242145 0 1 6 7 5 4 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 166062061781025 0 1 5 4 7 6 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 165225361846305 0 1 3 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 164342632046625 0 1 5 4 10 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_3 G r3_10) r3_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                        · exact Or.inr (fast10 74111179628800 2 3 10 11 7 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_2 G b2_6))
                · exact Or.inr (fast10 225642445345 0 1 9 8 5 4 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
              · rcases e27 G with r2_11|b2_11
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 80779747222800 1 5 4 11 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                  · exact Or.inr (fast10 76456703238400 2 3 4 11 10 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5))
                · exact Or.inr (fast10 186253274456320 2 3 4 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
            · exact Or.inr (fast10 509110139425 0 1 3 4 5 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
          · rcases e19 G with r1_11|b1_11
            · rcases e27 G with r2_11|b2_11
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 80780583789840 1 6 7 11 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                · rcases e49 G with r6_9|b6_9
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 132254978299425 0 1 6 9 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 130038775191585 0 1 6 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 130405949055745 0 3 2 5 4 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 92949125996800 2 3 4 10 11 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_2 G b2_5))
              · rcases e30 G with r3_6|b3_6
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 167569021489185 0 1 7 6 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 167422932224545 0 1 7 9 8 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                · exact Or.inr (fast10 186187964227840 2 3 6 7 9 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11))
            · exact Or.inr (fast10 57756847770145 0 1 11 10 4 5 8 9 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_0 G b0_2))

theorem b910_639 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (r0_11 : G.red 0 11) (b2_5 : G.blue 2 5) (b3_4 : G.blue 3 4) (b7_9 : G.blue 7 9) (r8_11 : G.red 8 11) (r1_10 : G.red 1 10) (b2_4 : G.blue 2 4) (b1_6 : G.blue 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e44 G with r5_8|b5_8
  · rcases e32 G with r3_8|b3_8
    · rcases e58 G with r9_10|b9_10
      · rcases e37 G with r4_7|b4_7
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 158365379753505 0 1 5 4 7 2 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) r3_8 r8_11 (r11_0 G r0_11))
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 9931124340240 1 5 4 7 6 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_1 G r1_10))
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 158365480415265 0 1 5 4 7 6 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) r3_8 r8_11 (r11_0 G r0_11))
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 167157177802785 0 1 5 4 7 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e6 G with r0_8|b0_8
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 521137324065 0 1 5 4 7 6 9 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_3 G r3_9) r3_8 (r8_0 G r0_8))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 131981496287265 0 1 5 4 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 167628282028065 0 1 5 4 8 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 165443485827105 0 1 5 4 7 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 76383370420480 2 3 6 11 10 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5))
                  · exact Or.inr (fast10 663628314145 0 1 6 4 5 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e22 G with r2_6|b2_6
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 158365194941985 0 1 5 7 6 2 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 r8_11 (r11_0 G r0_11))
            · rcases e5 G with r0_7|b0_7
              · exact Or.inl (fast9 363330561825 0 1 5 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 158349122360865 0 1 5 8 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e34 G with r3_10|b3_10
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 167156704634145 0 1 7 6 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 167143067899425 0 1 5 8 3 2 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_3 G r3_8) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 92360645581345 0 1 6 10 11 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 167128507643425 0 1 6 4 5 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
          · rcases e1 G with r0_3|b0_3
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 167499433009185 0 1 5 4 9 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 95137824018465 0 1 5 4 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                · rcases e54 G with r7_10|b7_10
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 7178302820385 0 1 5 6 7 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 167144829507105 0 1 5 8 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_3 G r3_8) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 167144930168865 0 1 5 8 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_3 G r3_8) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 167628282028065 0 1 5 4 8 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 167486547846945 0 1 5 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 151003584727585 0 1 6 7 9 8 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 167623986799905 0 1 5 8 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 111640209459745 0 1 6 7 10 11 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 167628282028065 0 1 5 4 8 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_9 r9_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 370500151585 0 1 6 7 9 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
      · rcases e41 G with r4_11|b4_11
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 95137824018465 0 1 5 4 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
          · rcases e55 G with r7_11|b7_11
            · rcases e46 G with r5_10|b5_10
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 158349122360865 0 1 5 8 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e10 G with r1_2|b1_2
                  · exact Or.inl (fast9 164948226884385 0 1 2 3 8 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 158353300154145 0 1 5 4 8 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_7 r7_11 (r11_0 G r0_11))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 158353417592865 0 1 5 4 8 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 158763469535265 0 1 5 4 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 158765734428705 0 1 5 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                              · rcases e16 G with r1_8|b1_8
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 167147245692705 0 1 5 4 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 74169799237665 0 1 10 11 8 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_3 G r3_8) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                    · exact Or.inr (fast10 148846442490145 0 1 6 4 5 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 289466328865 0 1 8 9 6 7 2 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_5 (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                            · exact Or.inr (fast10 130087094229025 0 1 6 7 9 10 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_0 G b0_4))
                    · exact Or.inr (fast10 370500151585 0 1 6 7 9 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 6941799131425 0 1 6 7 9 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 b9_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 167499433009185 0 1 5 4 9 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_8 r8_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 95040160966945 0 1 6 7 11 10 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 130087094098465 0 1 6 7 9 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 370501253665 0 1 6 7 9 8 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
  · exact Or.inr (fast10 370499164705 0 1 6 7 9 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_640 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (r0_11 : G.red 0 11) (b2_5 : G.blue 2 5) (b3_4 : G.blue 3 4) (b7_9 : G.blue 7 9) (r8_11 : G.red 8 11) (b1_10 : G.blue 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e59 G with r9_11|b9_11
  · rcases e51 G with r6_11|b6_11
    · rcases e16 G with r1_8|b1_8
      · rcases e20 G with r2_4|b2_4
        · exact Or.inl (fast9 158845073909025 0 1 5 4 2 3 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_0 G r0_11))
        · rcases e55 G with r7_11|b7_11
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 158619702154785 0 1 8 9 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
            · rcases e6 G with r0_8|b0_8
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 123735159078945 0 1 5 4 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 158619450496545 0 1 8 9 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e40 G with r4_10|b4_10
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 113903693463585 0 1 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 164334042120225 0 1 5 4 10 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 73669585295905 0 1 10 11 3 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 158692719747105 0 1 5 8 9 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 130382325645345 0 1 5 4 8 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 73669268757025 0 1 10 11 3 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                            · exact Or.inr (fast10 3734340147745 0 1 10 4 8 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 3807645010465 0 1 10 4 5 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 88549344179745 0 1 5 4 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 74357024319265 0 1 10 11 4 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 74357024449825 0 1 10 11 2 3 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
              · rcases e40 G with r4_10|b4_10
                · rcases e35 G with r3_11|b3_11
                  · exact Or.inl (fast9 164334042120225 0 1 5 4 10 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 74330968970785 0 1 10 11 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 3962225055265 0 1 10 4 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e38 G with r4_8|b4_8
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 130313606172705 0 1 5 4 8 10 11 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_0 G r0_3))
              · exact Or.inr (fast10 73668730792225 0 1 10 11 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 74111003433505 0 1 10 11 7 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
      · rcases e42 G with r5_6|b5_6
        · rcases e27 G with r2_11|b2_11
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 95137890865185 0 1 5 6 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
            · exact Or.inr (fast10 289214540065 0 1 8 9 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 169540697094160 1 8 9 7 6 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
        · exact Or.inr (fast10 289213553185 0 1 8 9 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
    · rcases e38 G with r4_8|b4_8
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 158900908488225 0 1 5 4 8 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_11 (r11_0 G r0_11))
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 130313606172705 0 1 5 4 8 10 11 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_0 G r0_3))
          · exact Or.inr (fast10 74184369678625 0 1 10 11 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
      · rcases e43 G with r5_7|b5_7
        · rcases e50 G with r6_10|b6_10
          · exact Or.inl (fast9 165507725525025 0 1 5 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
          · exact Or.inr (fast10 3742326364705 0 1 10 6 7 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 73668981463585 0 1 10 11 6 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 74012605061665 0 1 10 11 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_641 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (r0_11 : G.red 0 11) (b2_5 : G.blue 2 5) (b3_4 : G.blue 3 4) (b7_9 : G.blue 7 9) (b8_11 : G.blue 8 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · rcases e14 G with r1_6|b1_6
    · rcases e34 G with r3_10|b3_10
      · rcases e46 G with r5_10|b5_10
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 3661612738320 1 5 10 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_1 G r1_6))
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 167568151368720 1 5 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e16 G with r1_8|b1_8
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 7186324680720 1 6 7 4 5 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_3 G r3_10) r3_9 (r9_8 G) (r8_1 G r1_8))
                · rcases e18 G with r1_10|b1_10
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 167568199406625 0 1 6 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 163161515784225 0 1 5 10 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_0 G r0_11))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 167569273147425 0 1 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 167559561441345 0 5 4 1 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 167486546798385 0 5 1 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_1 G r1_5) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 151076884122145 0 1 4 6 7 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e7 G with r0_9|b0_9
                                · rcases e40 G with r4_10|b4_10
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 8316186427425 0 1 6 7 5 4 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_3 G r3_10) r3_9 (r9_0 G r0_9))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 10330520451105 0 1 6 7 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_0 G r0_10))
                                      · rcases e17 G with r1_9|b1_9
                                        · rcases e41 G with r4_11|b4_11
                                          · exact Or.inl (fast9 95176478721825 0 1 5 4 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_0 G r0_9))
                                          · rcases e10 G with r1_2|b1_2
                                            · exact Or.inl (fast9 167263213139025 0 9 3 2 1 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_3 G r3_9) (r3_2 G) (r2_1 G r1_2) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                            · exact Or.inr (fast10 141181223256865 0 1 2 3 7 9 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_9 (b9_8 G) b8_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 224825796385 0 1 9 8 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 132311847350785 0 2 3 7 9 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 141464749434625 0 5 4 6 7 3 2 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 74103095099905 0 2 10 11 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 169841881526785 0 2 3 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 74102950369825 0 1 10 11 8 9 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · rcases e42 G with r5_6|b5_6
                · rcases e54 G with r7_10|b7_10
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 7178302820385 0 1 5 6 7 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                    · exact Or.inr (fast10 289214540065 0 1 8 9 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 75880915835425 0 1 8 11 10 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 289213553185 0 1 8 9 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 151076894613760 2 3 4 6 7 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5))
      · exact Or.inr (fast10 74103095107840 2 3 10 11 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
    · rcases e46 G with r5_10|b5_10
      · rcases e41 G with r4_11|b4_11
        · rcases e34 G with r3_10|b3_10
          · rcases e8 G with r0_10|b0_10
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 63178974461985 0 1 11 4 5 8 9 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_0 G r0_10))
              · exact Or.inr (fast10 370499164705 0 1 6 7 9 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 169841881526785 0 2 3 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 132311886633505 0 1 6 7 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 123515794135585 0 1 6 7 9 8 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 132311896033825 0 1 6 7 9 8 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_0 G b0_2))
  · exact Or.inr (fast10 53139064003105 0 1 11 8 9 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_642 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b0_7 : G.blue 0 7) (b1_6 : G.blue 1 6) (r5_9 : G.red 5 9) (b0_6 : G.blue 0 6) (b2_6 : G.blue 2 6) (r3_10 : G.red 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e37 G with r4_7|b4_7
  · rcases e24 G with r2_8|b2_8
    · exact Or.inl (fast9 132187823612160 2 3 9 5 4 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
    · rcases e7 G with r0_9|b0_9
      · exact Or.inl (fast9 113869518569505 0 1 5 4 7 11 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_0 G r0_9))
      · rcases e35 G with r3_11|b3_11
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 111275901722640 1 3 9 8 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5))
          · rcases e21 G with r2_5|b2_5
            · exact Or.inl (fast9 111275901722880 2 3 9 8 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
            · rcases e38 G with r4_8|b4_8
              · rcases e58 G with r9_10|b9_10
                · rcases e54 G with r7_10|b7_10
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 167633733488640 3 5 4 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 6895311532560 1 2 3 9 8 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 165507724677120 3 5 4 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_3 G r3_11))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 148870280782080 2 3 5 4 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 7178235973665 0 1 5 4 7 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                · rcases e19 G with r1_11|b1_11
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 7186825900065 0 1 5 4 7 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_10 (r10_3 G r3_10) r3_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e17 G with r1_9|b1_9
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 113903944085520 1 5 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 167633700061200 1 5 6 7 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_1 G r1_11))
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 111703512003600 1 5 3 2 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_1 G r1_9))
                                            · rcases e39 G with r4_9|b4_9
                                              · rcases e15 G with r1_7|b1_7
                                                · exact Or.inl (fast9 148797265240080 1 5 4 8 9 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                                                · exact Or.inr (fast10 185969802237025 0 9 8 2 3 1 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_1 G b1_3) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 186259985466145 0 1 2 5 4 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186040944362785 0 1 9 8 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 57900545738785 0 1 11 10 6 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 113975685874465 0 1 2 5 4 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 176574818563105 0 1 3 2 5 4 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 185819735667745 0 1 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186397341517345 0 1 6 4 5 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 726444561985 0 7 6 1 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e18 G with r1_10|b1_10
          · rcases e38 G with r4_8|b4_8
            · rcases e47 G with r5_11|b5_11
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 10412076786960 1 5 4 7 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 150931427569680 1 5 3 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 10412160671760 1 5 4 7 6 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 132166354018560 2 3 9 8 4 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) r4_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                        · rcases e17 G with r1_9|b1_9
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150931328335905 0 1 5 9 8 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 169475188295425 0 9 8 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 176145290401825 0 1 9 8 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 129745112303905 0 1 6 4 5 10 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 106279021606945 0 1 6 4 5 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 111275901722880 2 3 9 8 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
              · rcases e49 G with r6_9|b6_9
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 10412446982160 1 3 5 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                  · exact Or.inr (fast10 726444561985 0 7 6 1 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 176218271291425 0 1 6 9 8 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
          · exact Or.inr (fast10 111777111111745 0 7 6 1 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
  · rcases e11 G with r1_3|b1_3
    · rcases e48 G with r6_8|b6_8
      · exact Or.inl (fast9 74248551931920 1 3 10 11 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 111276035416080 1 3 9 8 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_1 G r1_5))
        · rcases e31 G with r3_7|b3_7
          · rcases e28 G with r3_4|b3_4
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 148805857255440 1 3 4 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
              · rcases e58 G with r9_10|b9_10
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 113839453519905 0 1 5 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 76373923733520 1 3 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e18 G with r1_10|b1_10
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 80781187752720 1 3 2 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_1 G r1_10))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 151002464593680 1 3 4 5 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_1 G r1_10))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 130038728005665 0 1 5 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                              · exact Or.inr (fast10 516307593505 0 1 7 4 5 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 186034198675585 0 8 9 4 5 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7) b1_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 95138954092560 1 3 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 113839452667920 1 5 4 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                            · exact Or.inr (fast10 176209747347745 0 1 8 9 4 5 6 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 95219483149345 0 1 6 2 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 186398197153825 0 1 7 4 5 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e58 G with r9_10|b9_10
              · rcases e17 G with r1_9|b1_9
                · rcases e25 G with r2_9|b2_9
                  · rcases e46 G with r5_10|b5_10
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 8065957573665 0 1 3 2 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 95147491602465 0 1 3 7 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 76519949410320 1 3 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 132217977185040 1 3 2 9 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_1 G r1_5))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 92979064961040 1 5 4 10 11 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_1 G r1_9))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 74257033881360 1 5 10 11 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                                · exact Or.inr (fast10 186105312343585 0 1 8 9 6 2 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e24 G with r2_8|b2_8
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 7099589932065 0 1 3 2 8 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 r8_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 167623990256400 1 3 2 8 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 167568154567440 1 3 2 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_1 G r1_11))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 132325258048545 0 1 3 2 9 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 111688342840080 1 3 2 8 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_1 G r1_9))
                                    · exact Or.inr (fast10 186032289441025 0 8 9 6 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186187965202465 0 1 6 7 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 185834704168225 0 1 6 8 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 57177445660705 0 1 11 10 5 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e57 G with r8_11|b8_11
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 132310767317025 0 1 3 5 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 148747608010785 0 1 3 9 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 111631376850960 1 3 7 6 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                            · exact Or.inr (fast10 186032355431425 0 8 9 2 3 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 176510325843745 0 1 6 5 4 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 186178293233185 0 1 6 8 9 2 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e27 G with r2_11|b2_11
                  · rcases e44 G with r5_8|b5_8
                    · rcases e40 G with r4_10|b4_10
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 70885592539920 1 3 2 11 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_1 G r1_5))
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 78499127239440 1 3 2 11 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5))
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 76519950393600 2 3 7 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
                            · exact Or.inr (fast10 176510325843745 0 1 6 5 4 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 186040887834145 0 1 9 8 6 2 3 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 226179315745 0 1 9 8 5 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 176145289414945 0 1 9 8 6 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 186397391860225 0 2 3 4 5 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e38 G with r4_8|b4_8
            · rcases e26 G with r2_10|b2_10
              · rcases e17 G with r1_9|b1_9
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 92910470046480 1 3 2 10 11 7 6 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_1 G r1_5))
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 92938807157520 1 3 2 10 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 92801368335120 1 3 2 10 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 10329399785505 0 1 5 4 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_0 G r0_10))
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 148797265240080 1 5 4 8 9 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                          · exact Or.inr (fast10 169325704529185 0 1 7 3 2 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 225576458785 0 1 9 8 6 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 185819130591265 0 1 6 5 4 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e17 G with r1_9|b1_9
              · rcases e27 G with r2_11|b2_11
                · rcases e40 G with r4_10|b4_10
                  · rcases e25 G with r2_9|b2_9
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 9178351875105 0 1 3 2 9 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 78434702730000 1 3 2 11 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_1 G r1_5))
                        · exact Or.inr (fast10 176575859864065 0 2 3 7 6 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 509545388065 0 1 6 5 4 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_0 G b0_7))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 76373118427920 1 3 2 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_1 G r1_5))
                    · exact Or.inr (fast10 186325429400065 0 2 3 7 6 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e58 G with r9_10|b9_10
                  · rcases e46 G with r5_10|b5_10
                    · rcases e7 G with r0_9|b0_9
                      · rcases e40 G with r4_10|b4_10
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 113869523530785 0 1 3 2 7 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_0 G r0_9))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 113869590638625 0 1 3 6 7 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_0 G r0_9))
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 130362999386145 0 1 3 5 4 10 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 509008517665 0 1 6 5 4 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 129745111324705 0 1 6 5 4 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_0 G b0_7))
                      · exact Or.inr (fast10 176074169551105 0 9 8 4 5 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 185819134907425 0 1 6 2 3 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 167632628419105 0 1 6 5 4 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
              · exact Or.inr (fast10 226146752545 0 1 9 8 4 5 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_7 (b7_0 G b0_7))
    · rcases e46 G with r5_10|b5_10
      · rcases e21 G with r2_5|b2_5
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 132166437576960 2 3 9 8 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
          · rcases e40 G with r4_10|b4_10
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 113457275347200 2 3 9 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
              · rcases e24 G with r2_8|b2_8
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 95147541930240 2 3 6 7 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 132187907170560 2 3 9 5 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 132392370066465 0 1 5 2 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 111640967389440 2 3 5 4 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_2 G r2_8))
                          · exact Or.inr (fast10 663663096865 0 1 3 2 6 5 4 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e18 G with r1_10|b1_10
                          · rcases e20 G with r2_4|b2_4
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 7249908421665 0 1 5 2 3 10 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_4 G r4_10) r4_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 151004341355280 1 5 2 3 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_1 G r1_10))
                                · exact Or.inr (fast10 728087606305 0 1 3 2 6 5 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 176574819546145 0 1 3 2 4 5 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 b6_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 74039457021985 0 1 10 11 9 8 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_7 (b7_0 G b0_7))
                        · exact Or.inr (fast10 176574786122785 0 1 3 2 6 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                · rcases e41 G with r4_11|b4_11
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 128867819331840 2 3 9 8 10 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                    · exact Or.inr (fast10 186253521728545 0 1 3 2 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 176357917668385 0 1 3 2 8 9 6 7 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) b4_11 (b11_0 G b0_11))
            · rcases e24 G with r2_8|b2_8
              · rcases e39 G with r4_9|b4_9
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 132187824595200 2 3 9 4 5 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                  · exact Or.inr (fast10 185819167470625 0 1 3 2 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186324355658785 0 1 3 2 6 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 185840920179745 0 1 3 2 8 6 7 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e38 G with r4_8|b4_8
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 150995852267520 3 5 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10))
            · rcases e52 G with r7_8|b7_8
              · rcases e18 G with r1_10|b1_10
                · rcases e59 G with r9_11|b9_11
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 131964484227105 0 1 5 4 8 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 150660746392080 1 2 3 5 4 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_1 G r1_10))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 151141243434000 1 5 3 2 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 115811513729040 1 5 4 8 9 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_1 G r1_10))
                          · exact Or.inr (fast10 185819484009505 0 1 3 2 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 176542354650145 0 1 3 2 5 4 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_9 b9_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 185818309490305 0 6 7 4 5 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 591217964065 0 1 3 2 5 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
          · rcases e58 G with r9_10|b9_10
            · rcases e49 G with r6_9|b6_9
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 111671166124065 0 1 5 3 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 726444561985 0 7 6 1 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 582661583905 0 1 3 2 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 186397291328545 0 1 3 2 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 185819168453665 0 1 3 2 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_643 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (r1_5 : G.red 1 5) (r3_9 : G.red 3 9) (b0_11 : G.blue 0 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b0_7 : G.blue 0 7) (b1_6 : G.blue 1 6) (r5_9 : G.red 5 9) (_b0_6 : G.blue 0 6) (b2_6 : G.blue 2 6) (b3_10 : G.blue 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · rcases e23 G with r2_7|b2_7
    · exact Or.inl (fast9 148668418433280 2 3 9 5 4 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
    · rcases e43 G with r5_7|b5_7
      · rcases e17 G with r1_9|b1_9
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 113903944085520 1 5 3 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 111688345124880 1 5 4 8 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_1 G r1_9))
            · rcases e12 G with r1_4|b1_4
              · rcases e57 G with r8_11|b8_11
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 151075479048225 0 1 4 5 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 130395210401040 1 4 5 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 113903879074320 1 2 3 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 113902535984400 1 4 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 132392371310625 0 1 4 5 3 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 111091346767905 0 1 4 5 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 246832054305 0 1 9 3 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 185819168457505 0 1 2 3 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 111568905847585 0 1 2 3 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 113903878160400 1 4 5 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                              · exact Or.inr (fast10 76529740571425 0 1 2 11 10 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 113902535128080 1 5 3 2 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                            · exact Or.inr (fast10 11291526141985 0 1 6 9 8 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 176364334957345 0 1 2 3 6 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 113548785125665 0 1 6 9 8 11 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_0 G b0_7))
              · rcases e47 G with r5_11|b5_11
                · rcases e24 G with r2_8|b2_8
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 92605408354560 2 3 9 10 11 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_2 G r2_8))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e21 G with r2_5|b2_5
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 10136129586465 0 1 9 3 2 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_8 r8_10 (r10_0 G r0_10))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 132187907170560 2 3 9 5 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
                            · exact Or.inr (fast10 185819164018465 0 1 4 5 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186367342765345 0 1 4 5 2 3 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 b6_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 436597917985 0 1 4 5 8 9 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) b2_7 (b7_0 G b0_7))
                  · exact Or.inr (fast10 186186899621665 0 1 4 6 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 94560839759905 0 1 4 5 11 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e48 G with r6_8|b6_8
          · rcases e24 G with r2_8|b2_8
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 132187824595200 2 3 9 4 5 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_2 G r2_8))
              · exact Or.inr (fast10 186025318319905 0 1 9 4 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186187419518785 0 7 6 1 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186042497926945 0 1 9 8 6 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 185819131578145 0 1 6 4 5 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e37 G with r4_7|b4_7
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 113903878283520 2 3 5 4 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
      · exact Or.inr (fast10 186251307419425 0 1 6 4 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e59 G with r9_11|b9_11
      · rcases e25 G with r2_9|b2_9
        · rcases e16 G with r1_8|b1_8
          · rcases e7 G with r0_9|b0_9
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 92990343247905 0 1 8 10 11 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 129745115763745 0 1 6 2 3 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_0 G b0_7))
            · exact Or.inr (fast10 185969232086785 0 9 8 4 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 185831793133345 0 1 8 4 7 6 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186251307419425 0 1 6 4 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 132375237663265 0 1 6 4 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
end WildCycles.Offset
