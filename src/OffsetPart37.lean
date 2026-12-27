import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_768 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (r9_11 : G.red 9 11) (b0_8 : G.blue 0 8) (r2_9 : G.red 2 9) (r1_9 : G.red 1 9) (b4_11 : G.blue 4 11) (r6_10 : G.red 6 10) (r5_10 : G.red 5 10) (b3_10 : G.blue 3 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e43 G with r5_7|b5_7
  · rcases e48 G with r6_8|b6_8
    · rcases e55 G with r7_11|b7_11
      · rcases e28 G with r3_4|b3_4
        · exact Or.inl (fast9 8350863663360 2 3 4 5 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
        · rcases e2 G with r0_4|b0_4
          · exact Or.inl (fast9 5722885128225 0 1 9 8 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 149079475749120 2 4 5 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9))
            · rcases e19 G with r1_11|b1_11
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 132166437568545 0 1 9 8 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                · rcases e22 G with r2_6|b2_6
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 76098348029985 0 1 9 11 10 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 149079475748880 1 4 5 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 167264939688720 1 9 2 3 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 167342217626640 1 8 9 2 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e53 G with r7_9|b7_9
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 57794813233185 0 1 11 10 5 7 6 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 727014847105 0 2 3 7 6 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 663693444385 0 1 5 3 2 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 76529740767265 0 1 4 11 10 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 94560301906465 0 1 5 4 11 10 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
              · rcases e39 G with r4_9|b4_9
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 95186197152000 2 8 6 7 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_2 G r2_9))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 6835848609825 0 1 9 4 5 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 92361819959905 0 2 3 10 11 1 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 57837758205985 0 1 11 10 3 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 131943093279265 0 1 5 4 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 94603251576865 0 1 5 4 11 10 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) b6_8 (b8_0 G b0_8))
  · exact Or.inr (fast10 131942556539425 0 1 5 7 6 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))

theorem b910_769 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_5 : G.blue 1 5) (b3_7 : G.blue 3 7) (b9_11 : G.blue 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · rcases e50 G with r6_10|b6_10
    · rcases e19 G with r1_11|b1_11
      · rcases e53 G with r7_9|b7_9
        · rcases e34 G with r3_10|b3_10
          · rcases e44 G with r5_8|b5_8
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 57213268219425 0 1 11 10 3 2 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_0 G r0_8))
              · rcases e18 G with r1_10|b1_10
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 160899196780560 1 10 6 7 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_1 G r1_11))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 57696443192865 0 1 11 10 3 2 9 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_7 G r7_9) r7_8 (r8_0 G r0_8))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 57683709284385 0 1 11 10 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 654532966945 0 1 5 4 6 7 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                        · exact Or.inr (fast10 88375834216225 0 1 5 4 11 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 88405462784545 0 1 5 4 11 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · rcases e25 G with r2_9|b2_9
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 57696443192865 0 1 11 10 3 2 9 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_7 G r7_9) r7_8 (r8_0 G r0_8))
                    · exact Or.inr (fast10 74038660106785 0 1 10 11 9 8 7 6 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_0 G b0_2))
                  · exact Or.inr (fast10 169875958097680 1 5 4 6 7 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_1 G b1_10))
            · rcases e51 G with r6_11|b6_11
              · rcases e26 G with r2_10|b2_10
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 6087948383265 0 1 3 2 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 58862593926945 0 1 11 6 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 654000405025 0 1 3 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                · exact Or.inr (fast10 169905490305280 2 3 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
              · exact Or.inr (fast10 105916161628705 0 1 5 8 9 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · rcases e38 G with r4_8|b4_8
            · rcases e7 G with r0_9|b0_9
              · rcases e27 G with r2_11|b2_11
                · rcases e16 G with r1_8|b1_8
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 53366948385825 0 1 11 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 57214961713185 0 1 11 10 6 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_0 G r0_8))
                      · rcases e52 G with r7_8|b7_8
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 57824839729185 0 1 11 10 6 7 8 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_4 G r4_8) r4_9 (r9_0 G r0_9))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 74317966632225 0 1 10 11 2 3 8 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_7 G r7_8) r7_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 516557281825 0 1 5 7 6 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 74013031701025 0 1 10 11 9 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 132376263957025 0 1 5 7 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 149096906317840 1 5 4 6 7 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                · exact Or.inr (fast10 167127465359905 0 1 5 4 6 7 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
              · exact Or.inr (fast10 167814660124705 0 1 5 4 6 7 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
            · exact Or.inr (fast10 132375190477345 0 1 5 4 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · rcases e35 G with r3_11|b3_11
          · rcases e26 G with r2_10|b2_10
            · rcases e48 G with r6_8|b6_8
              · rcases e40 G with r4_10|b4_10
                · rcases e32 G with r3_8|b3_8
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 61611312629025 0 1 11 3 2 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_0 G r0_8))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 62708250592545 0 1 11 3 2 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 63105962360865 0 1 11 3 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 57215279235105 0 1 11 10 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 59406242825505 0 1 11 3 2 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 59412290487585 0 1 11 3 2 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_0 G r0_8))
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 59414547547425 0 1 11 3 2 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 92803509033505 0 1 5 10 11 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 298621245985 0 1 5 9 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 59414547547425 0 1 11 3 2 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 169906225042465 0 1 5 2 3 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 517094021665 0 1 5 4 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 111533861673505 0 1 5 4 10 11 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 509040957985 0 1 5 4 6 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 151115827251745 0 1 5 4 6 7 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
          · exact Or.inr (fast10 141220222638625 0 1 5 4 6 7 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · rcases e45 G with r5_9|b5_9
        · rcases e24 G with r2_8|b2_8
          · rcases e53 G with r7_9|b7_9
            · rcases e38 G with r4_8|b4_8
              · rcases e46 G with r5_10|b5_10
                · rcases e8 G with r0_10|b0_10
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 9180077564160 2 3 4 5 9 7 6 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 10275294216225 0 1 4 5 9 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_0 G r0_10))
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 57627594727680 2 3 11 10 5 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_2 G r2_8))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 10331409626145 0 1 3 2 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 10274692595745 0 1 6 7 9 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_10 (r10_0 G r0_10))
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 10322825191680 2 3 8 4 5 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_2 G r2_10))
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 3750923599905 0 1 10 6 7 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 169906022866960 1 5 4 6 7 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                            · exact Or.inr (fast10 150634790943265 0 1 5 4 6 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 3750923599905 0 1 10 6 7 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 74036764252705 0 1 10 11 9 8 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 169325956051585 0 2 3 7 6 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 57176875244065 0 1 11 10 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 53075176233505 0 1 11 9 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
            · rcases e35 G with r3_11|b3_11
              · rcases e40 G with r4_10|b4_10
                · rcases e29 G with r3_5|b3_5
                  · rcases e26 G with r2_10|b2_10
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 113288356780065 0 1 4 5 3 11 10 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_0 G r0_8))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 10193940783360 2 3 5 9 8 6 7 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) r4_10 (r10_2 G r2_10))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 150655440287265 0 1 7 6 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 9912842741025 0 1 6 8 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_0 G r0_10))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 9913379611905 0 7 6 8 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_0 G r0_10))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 9925809292065 0 1 2 3 5 4 8 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_6 G r6_8) r6_10 (r10_0 G r0_10))
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 9906212263425 0 8 4 5 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                                        · rcases e33 G with r3_9|b3_9
                                          · rcases e43 G with r5_7|b5_7
                                            · exact Or.inl (fast9 10120962842880 2 3 9 8 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_2 G r2_10))
                                            · rcases e41 G with r4_11|b4_11
                                              · exact Or.inl (fast9 150985287090945 0 8 2 3 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                              · rcases e32 G with r3_8|b3_8
                                                · rcases e16 G with r1_8|b1_8
                                                  · exact Or.inl (fast9 10320814298145 0 1 8 2 3 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                                                  · exact Or.inr (fast10 88250848287265 0 1 8 9 11 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                                · exact Or.inr (fast10 123581788341025 0 1 2 3 8 9 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_0 G b0_7))
                                          · rcases e46 G with r5_10|b5_10
                                            · rcases e54 G with r7_10|b7_10
                                              · rcases e47 G with r5_11|b5_11
                                                · exact Or.inl (fast9 62700202041600 2 3 11 5 4 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_2 G r2_10))
                                                · exact Or.inr (fast10 105899556881185 0 1 2 3 9 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 130293537413665 0 1 4 6 7 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                            · exact Or.inr (fast10 113595988394785 0 1 2 3 9 11 10 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_0 G b0_7))
                                  · exact Or.inr (fast10 53075176233505 0 1 11 9 8 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 169325956051585 0 2 3 7 6 4 5 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 509040957985 0 1 5 4 6 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 151115827251745 0 1 5 4 6 7 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                  · exact Or.inr (fast10 53052887767585 0 1 11 9 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 111533861673505 0 1 5 4 10 11 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 141220222638625 0 1 5 4 6 7 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 176576107079440 1 5 4 6 7 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_1 G b1_11))
        · exact Or.inr (fast10 53053706639905 0 1 11 9 5 4 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · rcases e24 G with r2_8|b2_8
      · rcases e41 G with r4_11|b4_11
        · rcases e45 G with r5_9|b5_9
          · rcases e55 G with r7_11|b7_11
            · rcases e33 G with r3_9|b3_9
              · rcases e16 G with r1_8|b1_8
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 150985287090960 1 8 2 3 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_1 G r1_10))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 105799947198720 2 3 9 5 4 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_2 G r2_8))
                    · exact Or.inr (fast10 74038911212065 0 1 10 11 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 94848027761185 0 1 8 9 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 130292215224865 0 1 5 4 6 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 129744606894625 0 1 5 4 6 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 94835146005025 0 1 5 9 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 94560268360225 0 1 5 4 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 130330869893665 0 1 5 4 6 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
  · rcases e40 G with r4_10|b4_10
    · rcases e54 G with r7_10|b7_10
      · rcases e25 G with r2_9|b2_9
        · rcases e35 G with r3_11|b3_11
          · rcases e47 G with r5_11|b5_11
            · rcases e17 G with r1_9|b1_9
              · rcases e50 G with r6_10|b6_10
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 60028346507520 2 3 11 5 4 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 115654887232545 0 1 9 2 3 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 169906309169185 0 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e29 G with r3_5|b3_5
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 78718166250000 1 2 3 11 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_1 G r1_9))
                    · exact Or.inr (fast10 149096937571105 0 1 2 3 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 149096940716065 0 1 5 3 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 662590337665 0 2 3 7 6 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 141400078692865 0 2 3 7 6 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 141400611254305 0 1 5 4 6 7 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 663122901025 0 1 5 4 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 149097192620065 0 1 5 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
    · exact Or.inr (fast10 149096652747265 0 2 3 7 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))

theorem b910_770 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r0_10 : G.red 0 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e24 G with r2_8|b2_8
  · exact Or.inl (fast9 150858310378785 0 1 9 8 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
  · rcases e39 G with r4_9|b4_9
    · exact Or.inl (fast9 150841136013345 0 1 9 4 5 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
    · rcases e19 G with r1_11|b1_11
      · rcases e38 G with r4_8|b4_8
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 10118949599265 0 1 9 8 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_0 G r0_10))
          · rcases e15 G with r1_7|b1_7
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 150635075880225 0 1 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 53429936804880 1 7 11 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e5 G with r0_7|b0_7
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 148870280773665 0 1 5 4 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 436211058465 0 1 5 4 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 140963249221665 0 1 9 8 4 5 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 150858316972065 0 1 9 8 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 57610988888320 2 3 11 10 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 150929990352945 0 7 1 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_1 G r1_7) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 113902588529185 0 1 6 4 5 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 150856437952545 0 1 9 8 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 76375944344065 0 2 3 11 10 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e1 G with r0_3|b0_3
              · exact Or.inl (fast9 151066888118385 0 3 5 4 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
              · exact Or.inr (fast10 9239347439905 0 1 7 6 4 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 150635075880225 0 1 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e35 G with r3_11|b3_11
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 150858125832225 0 1 9 8 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e47 G with r5_11|b5_11
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 150840668086305 0 1 9 6 7 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 150857780846625 0 1 9 8 7 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) r3_5 r5_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 150634975487265 0 1 5 4 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 150841136796705 0 1 9 2 3 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 150858316664865 0 1 9 8 3 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 150858315620385 0 1 9 8 5 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 150634825469985 0 1 4 5 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 150840983703585 0 1 9 5 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 379941263905 0 1 4 5 9 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 150634789826625 0 5 4 1 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 115450067515425 0 1 4 5 7 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 74248805220865 0 2 10 11 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 150634976470305 0 1 4 5 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 76373168753185 0 1 6 11 10 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 115450133379105 0 1 5 6 7 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 113284145715745 0 1 4 5 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 150931174001185 0 1 4 9 8 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 111091598428705 0 1 4 5 10 11 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_0 G b0_2))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 150634223849505 0 1 6 7 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e33 G with r3_9|b3_9
                              · rcases e16 G with r1_8|b1_8
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 150634223726625 0 1 6 7 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 129743505149985 0 1 6 7 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e27 G with r2_11|b2_11
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 150993873430305 0 1 5 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e18 G with r1_10|b1_10
                                            · rcases e40 G with r4_10|b4_10
                                              · exact Or.inl (fast9 115449852874785 0 1 6 7 3 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                                              · rcases e7 G with r0_9|b0_9
                                                · exact Or.inl (fast9 150771941271345 0 9 1 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_1 G r1_9) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                                · exact Or.inr (fast10 132668374516225 0 2 6 7 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 3661618350625 0 1 10 8 9 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 57610671358465 0 2 11 10 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 74330723918080 2 3 10 11 4 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
                                · exact Or.inr (fast10 92374167849505 0 1 8 10 11 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                              · exact Or.inr (fast10 150883617153280 2 3 9 6 7 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 150856438075425 0 1 9 8 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 131981179750945 0 1 6 7 5 4 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_0 G b0_2))
                            · exact Or.inr (fast10 516525824545 0 1 6 7 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · rcases e14 G with r1_6|b1_6
                  · rcases e5 G with r0_7|b0_7
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 150634975487265 0 1 5 4 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 97857666834465 0 1 6 7 11 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_10 (r10_0 G r0_10))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 150995752476705 0 1 5 8 9 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 151046755479585 0 1 5 4 7 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 151067471933505 0 7 6 1 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 92374166866465 0 1 8 10 11 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 150633685872705 0 7 6 1 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_1 G r1_6) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 95140408664320 2 3 4 5 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 150634976466465 0 1 4 5 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 95137825004065 0 1 4 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 113493056692480 2 3 9 4 5 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 76519976236560 1 6 7 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                        · exact Or.inr (fast10 111070697501185 0 2 3 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 74185516122625 0 2 10 11 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e37 G with r4_7|b4_7
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 10121097203745 0 1 9 8 3 5 4 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_7 r7_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 111090461051425 0 1 6 7 10 11 5 4 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_2 G b2_8) (b2_0 G b0_2))
                      · exact Or.inr (fast10 131981180733985 0 1 6 7 4 5 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_0 G b0_2))
                    · exact Or.inr (fast10 113284113275425 0 1 6 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e14 G with r1_6|b1_6
              · rcases e43 G with r5_7|b5_7
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 150634539139185 0 4 5 3 7 6 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_1 G r1_6) r1_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 150634222348065 0 1 6 7 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e45 G with r5_9|b5_9
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 10240332429345 0 1 6 7 9 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_0 G r0_10))
                          · rcases e15 G with r1_7|b1_7
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 151047292077345 0 1 5 3 2 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 150922740129825 0 1 8 9 5 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 151076819976225 0 1 5 3 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 r7_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e32 G with r3_8|b3_8
                                        · exact Or.inl (fast9 10331412774945 0 1 5 3 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                                        · rcases e23 G with r2_7|b2_7
                                          · exact Or.inl (fast9 92360647149345 0 1 6 10 11 7 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_0 G r0_5))
                                          · exact Or.inr (fast10 92374160795425 0 1 8 10 11 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 92372006954785 0 1 8 10 11 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 132229309818145 0 1 8 9 2 3 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_0 G b0_4))
                            · exact Or.inr (fast10 131980923135265 0 1 7 6 2 3 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_0 G b0_4))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 129744673719585 0 1 5 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e15 G with r1_7|b1_7
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 150633936082545 0 6 7 5 3 2 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_1 G r1_2) r1_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 95137830683425 0 1 2 3 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 131980923135265 0 1 7 6 2 3 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_0 G b0_4))
                          · exact Or.inr (fast10 76373285220865 0 2 3 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 76375407604225 0 2 3 11 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                · exact Or.inr (fast10 57610988888320 2 3 11 10 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6))
              · exact Or.inr (fast10 148803487570465 0 1 6 4 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
      · rcases e30 G with r3_6|b3_6
        · rcases e23 G with r2_7|b2_7
          · rcases e54 G with r7_10|b7_10
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 150858310374945 0 1 9 8 3 2 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 10121095702305 0 1 9 8 5 3 2 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_7 r7_10 (r10_0 G r0_10))
                · rcases e50 G with r6_10|b6_10
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 130396551394320 1 5 3 2 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 225760868385 0 1 9 8 4 5 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_0 G r0_7))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 94560536789025 0 1 5 4 11 10 6 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_3 G r3_6) r3_7 (r7_0 G r0_7))
                          · rcases e33 G with r3_9|b3_9
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 5500078159905 0 1 5 4 10 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) r2_7 (r7_0 G r0_7))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 10172498990625 0 1 5 9 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 57690007378465 0 1 11 10 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 57745842084385 0 1 11 10 8 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 115450737345825 0 1 5 3 2 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 52805171172385 0 1 11 2 3 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 57209056041505 0 1 11 10 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 57764458465825 0 1 11 10 7 6 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
          · exact Or.inr (fast10 57610946939425 0 1 11 10 8 9 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
        · exact Or.inr (fast10 57608531057185 0 1 11 10 8 9 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))

theorem b910_771 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b0_10 : G.blue 0 10) (r6_8 : G.red 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e40 G with r4_10|b4_10
  · exact Or.inl (fast9 93013542109200 1 5 4 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
  · rcases e27 G with r2_11|b2_11
    · exact Or.inl (fast9 88615495414800 1 5 3 2 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
    · rcases e45 G with r5_9|b5_9
      · rcases e26 G with r2_10|b2_10
        · exact Or.inl (fast9 150931428614400 2 3 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
        · rcases e33 G with r3_9|b3_9
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 158701309673505 0 1 5 3 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 150931427569680 1 5 3 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
              · rcases e15 G with r1_7|b1_7
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 654565397520 1 5 4 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 434673119265 0 1 7 6 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 93013541924880 1 5 3 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 88615496712225 0 1 5 4 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e25 G with r2_9|b2_9
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 92979065813025 0 1 5 10 11 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 641933279265 0 1 5 4 8 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_0 G r0_9))
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 444934931745 0 1 5 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 646513181985 0 1 5 3 2 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_0 G r0_9))
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 158701308621840 1 5 3 2 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_1 G r1_11))
                                          · exact Or.inr (fast10 59376471135265 0 1 11 2 3 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                      · exact Or.inr (fast10 3881191228705 0 1 10 3 2 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 654566245665 0 1 5 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e3 G with r0_5|b0_5
                                      · rcases e14 G with r1_6|b1_6
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 646513181985 0 1 5 3 2 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_0 G r0_9))
                                          · rcases e10 G with r1_2|b1_2
                                            · exact Or.inl (fast9 106207835603745 0 1 2 3 5 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                            · rcases e38 G with r4_8|b4_8
                                              · exact Or.inl (fast9 641933279265 0 1 5 4 8 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_0 G r0_9))
                                              · rcases e11 G with r1_3|b1_3
                                                · exact Or.inl (fast9 88615497510945 0 1 3 5 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                                · exact Or.inr (fast10 185853268145185 0 1 3 2 7 6 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 167569273783585 0 1 6 7 2 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 3661336479265 0 1 10 8 9 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 179222133359905 0 1 10 3 2 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 3743215666465 0 1 10 3 2 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e23 G with r2_7|b2_7
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 517160846625 0 1 5 3 2 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 57794776565520 1 5 11 10 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_1 G r1_9))
                                    · rcases e11 G with r1_3|b1_3
                                      · rcases e58 G with r9_10|b9_10
                                        · exact Or.inl (fast9 148868944634640 1 3 2 7 8 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5))
                                        · rcases e38 G with r4_8|b4_8
                                          · exact Or.inl (fast9 645411578640 1 3 2 7 6 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_1 G r1_9))
                                          · rcases e43 G with r5_7|b5_7
                                            · rcases e21 G with r2_5|b2_5
                                              · exact Or.inl (fast9 88615497507600 1 3 2 5 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                                              · rcases e54 G with r7_10|b7_10
                                                · exact Or.inl (fast9 76520868552720 1 3 5 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                                                · exact Or.inr (fast10 5124742731265 0 6 7 10 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                            · exact Or.inr (fast10 5125598360065 0 2 3 10 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 637351986960 1 5 4 8 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_1 G r1_9))
                                        · exact Or.inr (fast10 95283967439905 0 1 3 2 11 10 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_0 G b0_9))
                                  · rcases e24 G with r2_8|b2_8
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 645405050640 1 5 4 7 6 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_1 G r1_9))
                                      · exact Or.inr (fast10 108854242723105 0 1 10 3 2 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 95283887437825 0 6 4 5 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 237676019745 0 1 9 3 7 6 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 9523354105345 0 5 4 6 7 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 4026112951585 0 1 10 3 2 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 4026649691425 0 1 10 3 2 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 434671491105 0 1 7 6 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                          · exact Or.inr (fast10 3661050153505 0 1 10 8 9 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                        · exact Or.inr (fast10 3661040757025 0 1 10 8 9 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                · rcases e21 G with r2_5|b2_5
                  · rcases e39 G with r4_9|b4_9
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 93013541924880 1 5 3 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 384268787745 0 1 5 4 9 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 141035830452480 2 3 4 9 8 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_2 G r2_5))
                            · exact Or.inr (fast10 150676915447585 0 1 7 6 4 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                        · exact Or.inr (fast10 134141297661985 0 1 7 6 4 5 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 167569021798945 0 1 7 6 4 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 384268787745 0 1 5 4 9 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                      · exact Or.inr (fast10 167569021798945 0 1 7 6 4 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                    · exact Or.inr (fast10 150676921714465 0 1 7 6 4 5 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
          · rcases e5 G with r0_7|b0_7
            · rcases e12 G with r1_4|b1_4
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 32619320865 0 1 4 5 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                · rcases e47 G with r5_11|b5_11
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 93013541924880 1 5 3 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 436212041505 0 1 4 5 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 32621417505 0 1 4 2 3 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 148870281756705 0 1 4 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 158701310902305 0 1 4 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                              · rcases e15 G with r1_7|b1_7
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 444937028385 0 1 2 3 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e52 G with r7_8|b7_8
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 148458065559585 0 1 4 5 8 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 36897510945 0 1 4 5 3 2 6 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 r6_8 (r8_7 G r7_8) (r7_0 G r0_7))
                                        · rcases e3 G with r0_5|b0_5
                                          · rcases e38 G with r4_8|b4_8
                                            · rcases e18 G with r1_10|b1_10
                                              · exact Or.inl (fast9 73699899605025 0 1 10 11 5 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                              · rcases e4 G with r0_6|b0_6
                                                · exact Or.inl (fast9 363082248225 0 1 4 8 9 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_0 G r0_6))
                                                · rcases e21 G with r2_5|b2_5
                                                  · exact Or.inl (fast9 18884032545 0 1 4 8 6 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_0 G r0_5))
                                                  · exact Or.inr (fast10 3659488913185 0 1 10 8 9 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                                            · exact Or.inr (fast10 186186966975265 0 1 2 3 9 8 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 8066093892385 0 1 2 3 9 8 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 11366497338145 0 1 2 3 9 8 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 11584399570465 0 1 7 6 4 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e19 G with r1_11|b1_11
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 167424103153680 1 4 5 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_1 G r1_11))
                            · exact Or.inr (fast10 11294025921025 0 2 3 9 8 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 64214065042465 0 1 11 2 3 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 11026060122145 0 1 7 6 4 5 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_0 G b0_10))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 654566376720 1 4 5 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                    · exact Or.inr (fast10 111276855927040 2 3 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
              · rcases e47 G with r5_11|b5_11
                · rcases e23 G with r2_7|b2_7
                  · rcases e44 G with r5_8|b5_8
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 94766578563105 0 1 9 5 11 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 74112216072225 0 1 10 11 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 76311237230625 0 1 5 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 148732942221345 0 1 5 9 8 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 246830618145 0 1 9 5 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                · exact Or.inr (fast10 111712166709025 0 1 4 6 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 11503331936545 0 1 4 6 7 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 169758586796065 0 1 4 5 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 11584936310305 0 1 4 6 7 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 99544461440545 0 1 4 5 11 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
            · rcases e10 G with r1_2|b1_2
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 88615497511440 1 2 3 5 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                · rcases e6 G with r0_8|b0_8
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 507972760080 1 2 3 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4))
                    · exact Or.inr (fast10 99544461440545 0 1 4 5 11 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 106215133972225 0 7 6 4 5 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 8068784472865 0 1 2 3 9 8 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e5 G with r0_7|b0_7
        · rcases e32 G with r3_8|b3_8
          · rcases e14 G with r1_6|b1_6
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 148453715891745 0 1 6 8 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 140963249344545 0 1 9 8 3 5 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e30 G with r3_6|b3_6
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 371920760865 0 1 5 4 9 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 148870280527905 0 1 5 3 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 32618341665 0 1 5 4 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 23994857505 0 1 5 4 8 6 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_3 G r3_6) (r3_2 G) r2_7 (r7_0 G r0_7))
                            · rcases e15 G with r1_7|b1_7
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 225041805345 0 1 9 8 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 148659830280225 0 1 9 8 3 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                  · rcases e35 G with r3_11|b3_11
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 148659924652065 0 1 9 8 3 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 654565393680 1 5 4 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                                        · rcases e52 G with r7_8|b7_8
                                          · rcases e4 G with r0_6|b0_6
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 517160846625 0 1 5 3 2 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                              · rcases e18 G with r1_10|b1_10
                                                · exact Or.inl (fast9 73703668864545 0 1 10 11 3 2 7 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 r7_8 (r8_6 G r6_8) (r6_0 G r0_6))
                                                · exact Or.inr (fast10 3712268933665 0 1 10 6 7 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                            · rcases e54 G with r7_10|b7_10
                                              · exact Or.inl (fast9 132167233462305 0 1 9 8 6 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                              · exact Or.inr (fast10 9241063862785 0 2 3 4 5 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 11439801905665 0 2 3 4 5 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                                    · rcases e12 G with r1_4|b1_4
                                      · exact Or.inl (fast9 654566376720 1 4 5 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                                      · exact Or.inr (fast10 148803441367585 0 1 4 5 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 10411879762465 0 1 7 6 4 5 9 8 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_0 G b0_2))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 92399362670625 0 1 5 10 11 7 6 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_8 (r8_0 G r0_8))
                            · rcases e35 G with r3_11|b3_11
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 95146997727345 0 7 6 3 11 10 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 3661869025825 0 1 10 8 9 5 4 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                              · exact Or.inr (fast10 57611239563520 2 3 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                          · exact Or.inr (fast10 169541523277825 0 8 9 5 4 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e6 G with r0_8|b0_8
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 444934931745 0 1 5 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 40673624865 0 1 2 3 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 11583618433825 0 1 2 3 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 169539644258305 0 8 9 5 4 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 11584943829505 0 2 3 6 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 167568204892705 0 1 6 4 5 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · rcases e12 G with r1_4|b1_4
            · rcases e19 G with r1_11|b1_11
              · rcases e54 G with r7_10|b7_10
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 32619320865 0 1 4 5 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 148436490081825 0 1 4 5 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 515551483425 0 1 4 5 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 148435835768865 0 1 4 5 3 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                          · exact Or.inr (fast10 169685708911105 0 2 3 8 9 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169694195841025 0 6 4 5 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 11358450430465 0 2 3 8 9 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 64278489551905 0 1 11 2 3 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 169694162286625 0 1 4 5 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 57611239555585 0 2 11 10 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_772 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b0_10 : G.blue 0 10) (_b6_8 : G.blue 6 8) (r3_9 : G.red 3 9) (r4_10 : G.red 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e57 G with r8_11|b8_11
    · exact Or.inl (fast9 123516971139105 0 1 5 3 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
    · rcases e38 G with r4_8|b4_8
      · exact Or.inl (fast9 436093612065 0 1 5 4 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
      · rcases e26 G with r2_10|b2_10
        · exact Or.inl (fast9 129744673719585 0 1 5 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
        · rcases e45 G with r5_9|b5_9
          · exact Or.inl (fast9 129950833508385 0 1 9 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 111052707889185 0 1 5 4 10 11 7 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_6 (r6_0 G r0_6))
            · exact Or.inr (fast10 169840260493825 0 2 3 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
  · rcases e25 G with r2_9|b2_9
    · exact Or.inl (fast9 92979064961040 1 5 4 10 11 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_1 G r1_9))
    · rcases e15 G with r1_7|b1_7
      · rcases e57 G with r8_11|b8_11
        · exact Or.inl (fast9 92868201119760 1 5 4 10 11 8 9 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_7 (r7_1 G r1_7))
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 57793623459600 1 7 11 10 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_1 G r1_9))
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 148642649751585 0 1 9 3 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
            · exact Or.inr (fast10 169840779462145 0 7 6 4 5 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e21 G with r2_5|b2_5
        · rcases e41 G with r4_11|b4_11
          · rcases e46 G with r5_10|b5_10
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 70988064982800 1 6 7 11 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_1 G r1_9))
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 140946069472545 0 1 9 3 2 5 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_0 G r0_7))
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167331932620065 0 1 9 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 106173609354000 1 3 2 5 4 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_1 G r1_9))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 76519950393360 1 3 7 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 93013424697360 1 5 4 10 11 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_1 G r1_9))
                          · exact Or.inr (fast10 186196294661665 0 1 7 6 9 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186333700052545 0 6 7 1 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 8350295460385 0 1 7 6 4 5 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
          · exact Or.inr (fast10 113903405435425 0 1 7 6 4 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
        · exact Or.inr (fast10 11584405833505 0 1 7 6 4 5 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))

theorem b910_773 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b0_10 : G.blue 0 10) (b6_8 : G.blue 6 8) (r3_9 : G.red 3 9) (b4_10 : G.blue 4 10) (r1_7 : G.red 1 7) (r4_11 : G.red 4 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · exact Or.inl (fast9 76486759645200 1 5 4 11 10 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) r3_9 (r9_1 G r1_9))
  · rcases e24 G with r2_8|b2_8
    · exact Or.inl (fast9 71022923704080 1 5 4 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
    · rcases e6 G with r0_8|b0_8
      · exact Or.inl (fast9 88550954790945 0 1 5 4 11 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
      · rcases e53 G with r7_9|b7_9
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 76486927414800 1 5 4 11 10 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 r7_9 (r9_1 G r1_9))
          · rcases e19 G with r1_11|b1_11
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 70988664637200 1 5 4 11 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_1 G r1_9))
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 123353764872225 0 1 9 3 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                · rcases e10 G with r1_2|b1_2
                  · rcases e45 G with r5_9|b5_9
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 113870324970000 1 2 3 5 4 11 10 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_1 G r1_9))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 158700123206160 1 2 3 7 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_1 G r1_11))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 123765930738465 0 1 2 3 5 4 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_9 (r9_0 G r0_9))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 105761292521505 0 1 9 5 4 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                              · exact Or.inr (fast10 7324337385985 0 2 3 6 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 7324337382145 0 3 2 6 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e35 G with r3_11|b3_11
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 582242157345 0 1 2 3 5 4 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 131943816905505 0 1 2 3 5 4 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 88543170158625 0 1 5 4 11 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                              · exact Or.inr (fast10 11358450430465 0 2 3 8 9 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 76454888354305 0 2 3 11 10 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 123507700150800 1 2 3 8 9 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
                          · exact Or.inr (fast10 9159712387585 0 2 3 8 9 5 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 4916284568065 0 2 3 10 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e32 G with r3_8|b3_8
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 88615379300385 0 1 5 4 11 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 158553557456400 1 7 9 8 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_1 G r1_11))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 76520750280720 1 5 4 11 10 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_1 G r1_9))
                            · exact Or.inr (fast10 9523926729505 0 1 2 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · rcases e3 G with r0_5|b0_5
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 130086784745505 0 1 7 3 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                          · rcases e46 G with r5_10|b5_10
                            · rcases e5 G with r0_7|b0_7
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 92361396225825 0 1 5 10 11 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_0 G r0_7))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 88513105393185 0 1 5 4 11 2 3 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 53285785731105 0 1 11 4 5 8 9 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_0 G r0_7))
                                      · exact Or.inr (fast10 76308860699425 0 1 2 11 10 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_0 G b0_6))
                                  · exact Or.inr (fast10 11018579821345 0 1 2 3 8 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 8133208982305 0 1 2 3 8 9 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 8130549859105 0 1 2 3 8 9 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                        · rcases e59 G with r9_11|b9_11
                          · rcases e54 G with r7_10|b7_10
                            · rcases e49 G with r6_9|b6_9
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 88512417533985 0 1 5 4 11 7 6 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_0 G r0_3))
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 148710645891105 0 1 5 9 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 158846515426320 1 5 3 2 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_1 G r1_11))
                                      · rcases e7 G with r0_9|b0_9
                                        · exact Or.inl (fast9 130396552445985 0 1 5 3 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 5125592811265 0 5 4 10 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 113271317807905 0 1 2 3 8 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 9230013252385 0 1 2 3 8 9 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 8819558662945 0 1 2 3 8 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 132375198122785 0 1 2 3 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 76486927410960 1 5 4 11 10 3 2 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 r7_9 (r9_1 G r1_9))
                        · exact Or.inr (fast10 11584692159265 0 1 2 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 6086144181025 0 1 2 3 10 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
            · rcases e21 G with r2_5|b2_5
              · rcases e30 G with r3_6|b3_6
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 132561567236880 1 5 2 3 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 123353165217825 0 1 9 3 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 71023024369680 1 5 4 11 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_1 G r1_9))
                      · exact Or.inr (fast10 57204814734625 0 1 11 10 2 3 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · rcases e44 G with r5_8|b5_8
                  · rcases e3 G with r0_5|b0_5
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 74184026775585 0 1 10 11 7 3 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 130018065272865 0 1 7 9 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 70988031428385 0 1 7 11 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 57900555139105 0 1 11 10 4 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 57196224804385 0 1 11 10 8 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 57217681745185 0 1 11 10 2 3 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
              · rcases e1 G with r0_3|b0_3
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 88512417533985 0 1 5 4 11 7 6 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_0 G r0_3))
                  · exact Or.inr (fast10 57836170577185 0 1 11 10 2 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 57196189034785 0 1 11 10 8 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
        · rcases e21 G with r2_5|b2_5
          · rcases e3 G with r0_5|b0_5
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 123515484782625 0 1 7 3 9 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 70988064982800 1 6 7 11 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_1 G r1_9))
                · rcases e34 G with r3_10|b3_10
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 75867117610785 0 1 7 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 132311887186465 0 1 6 7 9 8 11 10 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_0 G b0_2))
                  · exact Or.inr (fast10 132311886633505 0 1 6 7 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · rcases e34 G with r3_10|b3_10
              · rcases e30 G with r3_6|b3_6
                · rcases e27 G with r2_11|b2_11
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 111703512007440 1 5 2 3 10 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 129744673723425 0 1 5 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 71023024369680 1 5 4 11 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_1 G r1_9))
                        · exact Or.inr (fast10 9158609416705 0 2 3 8 9 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 57610420683265 0 2 11 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 9239895028225 0 2 3 6 7 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 4833862562305 0 2 3 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · rcases e57 G with r8_11|b8_11
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 70804836675600 1 5 4 11 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_1 G r1_6))
              · exact Or.inr (fast10 11365616518945 0 1 6 7 9 8 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) b4_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 169841884660225 0 2 5 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_774 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b0_10 : G.blue 0 10) (b6_8 : G.blue 6 8) (r3_9 : G.red 3 9) (b4_10 : G.blue 4 10) (r1_7 : G.red 1 7) (b4_11 : G.blue 4 11) (r2_9 : G.red 2 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · rcases e6 G with r0_8|b0_8
    · exact Or.inl (fast9 92949001039905 0 1 5 10 11 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
    · rcases e30 G with r3_6|b3_6
      · exact Or.inl (fast9 74287199320080 1 5 10 11 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_1 G r1_9))
      · rcases e10 G with r1_2|b1_2
        · rcases e45 G with r5_9|b5_9
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 129744675816225 0 1 2 3 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 95147491602960 1 2 3 7 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_1 G r1_8))
              · rcases e59 G with r9_11|b9_11
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 106035503776545 0 1 2 3 7 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 149053708972560 1 2 3 7 6 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                    · exact Or.inr (fast10 92372003625505 0 1 8 10 11 4 5 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 94845897513505 0 1 8 9 11 10 4 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 169758657360385 0 2 3 6 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 92979065813025 0 1 5 10 11 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
          · exact Or.inr (fast10 132667329102625 0 1 2 3 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
  · rcases e32 G with r3_8|b3_8
    · rcases e4 G with r0_6|b0_6
      · rcases e2 G with r0_4|b0_4
        · exact Or.inl (fast9 345899169345 0 4 5 1 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 436093339425 0 1 5 3 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 123559920813345 0 1 5 3 2 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 r9_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
            · exact Or.inr (fast10 132376069538305 0 2 7 6 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
      · rcases e35 G with r3_11|b3_11
        · rcases e38 G with r4_8|b4_8
          · exact Or.inl (fast9 141100683851280 1 5 4 8 9 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_1 G r1_7))
          · rcases e30 G with r3_6|b3_6
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 371919647760 1 5 4 2 9 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_1 G r1_7))
              · rcases e59 G with r9_11|b9_11
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 70713155876385 0 1 7 11 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 113595847291920 1 5 3 2 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 123735410491425 0 1 5 3 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 149053704986640 1 5 4 7 6 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                          · rcases e45 G with r5_9|b5_9
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 158606820402465 0 1 5 9 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 141220944041505 0 1 5 4 3 2 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 111671165272080 1 5 4 3 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_1 G r1_9))
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 141246712726800 1 5 4 3 2 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_1 G r1_7))
                                      · exact Or.inr (fast10 186106931249665 0 2 8 9 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 148659826091280 1 5 9 8 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_1 G r1_7))
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 129950831105040 1 5 9 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                                    · exact Or.inr (fast10 185852949260065 0 1 6 7 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e19 G with r1_11|b1_11
                                · rcases e23 G with r2_7|b2_7
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 158910621181200 1 5 6 7 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_1 G r1_11))
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 123735325754640 1 5 4 3 2 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                                      · exact Or.inr (fast10 169614538965025 0 1 8 9 5 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169759462654465 0 2 7 6 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 57619575734305 0 1 11 10 5 9 8 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) (b6_0 G b0_6))
                              · rcases e19 G with r1_11|b1_11
                                · rcases e52 G with r7_8|b7_8
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 92803658952720 1 5 3 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6))
                                    · exact Or.inr (fast10 113912255414305 0 1 6 7 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 11439801905665 0 2 3 4 5 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 57616992082465 0 1 11 10 5 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e7 G with r0_9|b0_9
                            · rcases e43 G with r5_7|b5_7
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 130362998015265 0 1 5 3 2 10 11 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_0 G r0_9))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 74287102851105 0 1 10 11 7 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 619921569825 0 1 5 4 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 70988665485345 0 1 5 11 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 92404231647745 0 2 3 10 11 5 4 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 92404232630785 0 2 3 10 11 4 5 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                            · rcases e37 G with r4_7|b4_7
                              · rcases e10 G with r1_2|b1_2
                                · exact Or.inl (fast9 105915782541840 1 2 3 8 9 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5))
                                · exact Or.inr (fast10 6223548597025 0 1 2 3 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 5125914898945 0 2 3 10 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 5061742047745 0 2 3 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                · rcases e5 G with r0_7|b0_7
                  · rcases e28 G with r3_4|b3_4
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 148848805692705 0 1 5 3 2 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 517815424545 0 1 5 4 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                        · exact Or.inr (fast10 111568658563585 0 2 4 5 10 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 130330955887105 0 2 3 4 5 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                  · exact Or.inr (fast10 111568910221825 0 2 4 5 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
            · rcases e7 G with r0_9|b0_9
              · rcases e19 G with r1_11|b1_11
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 106172937173025 0 1 5 4 7 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                  · rcases e45 G with r5_9|b5_9
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 111670022141985 0 1 7 6 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 106173004019745 0 1 5 6 7 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 76485591332385 0 1 7 11 10 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 619355596065 0 1 7 6 2 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                              · rcases e16 G with r1_8|b1_8
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 74287104417825 0 1 10 11 7 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                                  · rcases e49 G with r6_9|b6_9
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 106173607990305 0 1 5 2 3 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                                      · rcases e58 G with r9_10|b9_10
                                        · rcases e6 G with r0_8|b0_8
                                          · exact Or.inl (fast9 113839453519905 0 1 5 3 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 73710386382625 0 1 10 11 4 5 2 3 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 b6_8 (b8_0 G b0_8))
                                        · exact Or.inr (fast10 3595063171105 0 1 10 9 8 4 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_0 G b0_6))
                                    · exact Or.inr (fast10 3805479803425 0 1 10 5 4 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 4412950354465 0 1 8 10 5 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 74312866363425 0 1 10 11 7 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 11503341679105 0 2 3 6 7 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 3741055293985 0 1 10 5 4 9 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 11584943829505 0 2 3 6 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 57204809308705 0 1 11 10 5 4 8 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
              · rcases e37 G with r4_7|b4_7
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 88614841316880 1 5 4 7 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_7 r7_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9))
                  · exact Or.inr (fast10 95283890893825 0 6 3 2 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 9523359527425 0 2 3 6 7 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · rcases e39 G with r4_9|b4_9
          · rcases e7 G with r0_9|b0_9
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 76519942682145 0 1 7 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 74287104417825 0 1 10 11 7 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                · rcases e23 G with r2_7|b2_7
                  · rcases e16 G with r1_8|b1_8
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 654247491105 0 1 5 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 371786545185 0 1 5 4 9 8 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_0 G r0_7))
                        · exact Or.inr (fast10 108854495368225 0 1 10 2 3 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 148447028419105 0 1 8 6 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 108854239393825 0 1 10 5 4 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 76592292770305 0 2 3 11 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 76454887371265 0 2 3 11 10 5 4 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
    · rcases e18 G with r1_10|b1_10
      · rcases e43 G with r5_7|b5_7
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 151076282058000 1 5 7 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_1 G r1_10))
          · rcases e14 G with r1_6|b1_6
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 363078055440 1 5 4 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6))
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 589539862305 0 1 6 7 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 151114972419600 1 6 7 5 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_1 G r1_10))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 150772416660240 1 9 2 3 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_1 G r1_10))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 73668778555425 0 1 10 11 7 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_0 G r0_6))
                        · exact Or.inr (fast10 149096625406465 0 2 6 7 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 113613059142145 0 2 3 8 9 11 10 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) b4_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 129776787692065 0 1 6 4 5 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 169343672922625 0 2 3 8 6 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e37 G with r4_7|b4_7
        · rcases e59 G with r9_11|b9_11
          · rcases e49 G with r6_9|b6_9
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 111671165072400 1 5 3 2 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_1 G r1_9))
              · rcases e5 G with r0_7|b0_7
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 53053859849505 0 1 11 9 2 3 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                  · exact Or.inr (fast10 57209087498785 0 1 11 10 5 4 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · rcases e21 G with r2_5|b2_5
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 158881161434145 0 1 5 2 3 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_9 r9_11 (r11_0 G r0_11))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 590142788385 0 1 2 5 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 277183157025 0 1 2 9 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_3 G r3_9) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 620494209825 0 1 2 3 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 7323511981825 0 7 6 4 5 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 73701761915425 0 1 10 11 5 4 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 185839049458465 0 1 2 3 8 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 3335735506465 0 1 10 4 5 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 3814036183585 0 1 10 5 4 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 109367051786785 0 1 10 5 4 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 3334627236385 0 1 10 5 4 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_775 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (_r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b0_10 : G.blue 0 10) (b6_8 : G.blue 6 8) (r3_9 : G.red 3 9) (b4_10 : G.blue 4 10) (_r1_7 : G.red 1 7) (b4_11 : G.blue 4 11) (b2_9 : G.blue 2 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e42 G with r5_6|b5_6
  · rcases e5 G with r0_7|b0_7
    · rcases e26 G with r2_10|b2_10
      · exact Or.inl (fast9 95177601484560 1 5 6 7 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_9 (r9_1 G r1_9))
      · rcases e38 G with r4_8|b4_8
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 298910625825 0 1 3 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
          · exact Or.inr (fast10 169694275843105 0 1 3 2 9 8 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e19 G with r1_11|b1_11
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 225895802145 0 1 9 8 2 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_0 G r0_7))
            · rcases e47 G with r5_11|b5_11
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 208716317985 0 1 9 3 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 57520759529505 0 1 11 10 9 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) r3_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 70804954970145 0 1 5 11 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_0 G r0_7))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 589822981665 0 1 5 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 436262172705 0 1 6 5 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_0 G r0_7))
                            · rcases e54 G with r7_10|b7_10
                              · rcases e30 G with r3_6|b3_6
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 414787663905 0 1 6 5 4 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_0 G r0_7))
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 123146972251425 0 1 6 3 2 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 75868067104545 0 1 5 11 10 7 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) r3_6 (r6_0 G r0_6))
                                      · rcases e11 G with r1_3|b1_3
                                        · rcases e34 G with r3_10|b3_10
                                          · exact Or.inl (fast9 94560470464545 0 1 6 5 11 10 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_7 (r7_0 G r0_7))
                                          · rcases e43 G with r5_7|b5_7
                                            · rcases e52 G with r7_8|b7_8
                                              · rcases e10 G with r1_2|b1_2
                                                · exact Or.inl (fast9 131943901446945 0 1 2 3 6 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                                · exact Or.inr (fast10 5940116538145 0 1 2 3 10 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_0 G b0_6))
                                              · exact Or.inr (fast10 92395927908865 0 2 3 10 11 4 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 4834430759425 0 2 3 10 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 113838276293665 0 1 3 2 4 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 132231580373025 0 1 8 9 3 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 169612671477025 0 1 8 9 2 3 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e11 G with r1_3|b1_3
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 150771982152720 1 9 3 2 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_1 G r1_10))
                                  · exact Or.inr (fast10 3952535276065 0 1 10 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                · exact Or.inr (fast10 11027737818145 0 1 3 2 4 5 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
                        · rcases e43 G with r5_7|b5_7
                          · rcases e28 G with r3_4|b3_4
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 53294374674465 0 1 11 5 4 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                              · exact Or.inr (fast10 169759706973985 0 1 6 7 8 9 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169840237368865 0 1 6 4 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 11649081018145 0 1 6 7 5 4 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                    · rcases e16 G with r1_8|b1_8
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 150849826340880 1 8 9 3 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_3 G r3_9) r3_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 123435369910305 0 1 8 9 3 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 74176669222945 0 1 10 11 4 8 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 169614282065185 0 1 8 9 2 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e52 G with r7_8|b7_8
                · rcases e1 G with r0_3|b0_3
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 517815428385 0 1 5 4 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 581486088225 0 1 6 5 4 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                        · exact Or.inr (fast10 113902588529185 0 1 6 4 5 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                      · exact Or.inr (fast10 169549832323585 0 2 9 8 6 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169621252940545 0 3 2 9 8 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169549580665345 0 2 9 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e46 G with r5_10|b5_10
            · rcases e1 G with r0_3|b0_3
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 106134349320225 0 1 5 6 7 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 92940411113505 0 1 5 10 11 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                  · exact Or.inr (fast10 57829419715105 0 1 11 10 4 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · exact Or.inr (fast10 57754526263585 0 1 11 10 4 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 57827562752545 0 1 11 10 5 4 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
    · rcases e28 G with r3_4|b3_4
      · rcases e1 G with r0_3|b0_3
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 106134349320225 0 1 5 6 7 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
          · rcases e21 G with r2_5|b2_5
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 73668729280545 0 1 10 11 7 6 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
              · rcases e47 G with r5_11|b5_11
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 113800865943585 0 1 5 6 7 11 10 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_0 G r0_3))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 113251110131745 0 1 5 6 7 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 105778473111585 0 1 9 8 5 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                          · exact Or.inr (fast10 74103906141985 0 1 10 11 8 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 3670745285665 0 1 10 2 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 130105985217025 0 2 3 8 9 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 74320237169185 0 1 10 11 5 4 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
            · exact Or.inr (fast10 169840779462145 0 7 6 4 5 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 130041560703745 0 3 2 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 169686155687425 0 7 6 8 9 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_0 G b0_10))
  · rcases e18 G with r1_10|b1_10
    · rcases e52 G with r7_8|b7_8
      · rcases e1 G with r0_3|b0_3
        · rcases e38 G with r4_8|b4_8
          · exact Or.inl (fast9 73694399926305 0 1 10 11 7 8 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
          · rcases e14 G with r1_6|b1_6
            · rcases e5 G with r0_7|b0_7
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 517815428385 0 1 5 4 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 74185091081505 0 1 10 11 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 151004342534160 1 4 5 3 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_1 G r1_10))
                    · exact Or.inr (fast10 169831685097505 0 1 4 5 6 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 111276856902145 0 2 9 8 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 113902587546145 0 1 6 5 4 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
        · exact Or.inr (fast10 169621251957505 0 3 2 9 8 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 169549579682305 0 2 9 8 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 74320238152225 0 1 10 11 4 5 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))

theorem b910_776 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b0_10 : G.blue 0 10) (b6_8 : G.blue 6 8) (r3_9 : G.red 3 9) (b4_10 : G.blue 4 10) (b1_7 : G.blue 1 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · rcases e25 G with r2_9|b2_9
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 123353765532705 0 1 9 2 3 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
      · rcases e32 G with r3_8|b3_8
        · rcases e59 G with r9_11|b9_11
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 123353080353825 0 1 9 2 3 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 57794776561680 1 5 11 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_1 G r1_9))
              · rcases e21 G with r2_5|b2_5
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 141246713582625 0 1 5 2 3 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 123581394600720 1 5 2 3 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 141357945668880 1 5 4 3 2 6 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_1 G r1_9))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 158881161434145 0 1 5 2 3 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_9 r9_11 (r11_0 G r0_11))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 158692602312225 0 1 5 8 9 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 167495137784865 0 1 5 2 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 9092502886945 0 1 6 9 8 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 123735326610465 0 1 5 2 3 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 95177601480720 1 5 6 7 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_1 G r1_9))
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 111640966283520 2 5 4 3 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_2 G r2_8))
                                    · exact Or.inr (fast10 186114731671585 0 1 7 9 8 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e35 G with r3_11|b3_11
                                    · rcases e30 G with r3_6|b3_6
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 70988664633360 1 5 4 11 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_1 G r1_9))
                                        · exact Or.inr (fast10 131980928092705 0 1 7 6 5 4 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_0 G b0_2))
                                      · rcases e45 G with r5_9|b5_9
                                        · rcases e7 G with r0_9|b0_9
                                          · rcases e41 G with r4_11|b4_11
                                            · exact Or.inl (fast9 88581019564065 0 1 5 4 11 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                                            · exact Or.inr (fast10 167156705285665 0 1 7 6 3 2 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 185967897498625 0 9 8 2 3 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 186251314988065 0 1 6 2 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 129785376639265 0 1 6 5 4 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_0 G b0_8))
                            · rcases e45 G with r5_9|b5_9
                              · rcases e44 G with r5_8|b5_8
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 150922736985360 1 5 8 9 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_1 G r1_10))
                                  · rcases e39 G with r4_9|b4_9
                                    · rcases e26 G with r2_10|b2_10
                                      · exact Or.inl (fast9 150931327115520 2 5 4 9 8 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) r3_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                                      · rcases e42 G with r5_6|b5_6
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 132561569521920 2 3 4 5 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                                          · rcases e38 G with r4_8|b4_8
                                            · exact Or.inl (fast9 105915916427520 2 3 4 8 9 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5))
                                            · exact Or.inr (fast10 8285865010465 0 1 7 6 2 3 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                                        · rcases e41 G with r4_11|b4_11
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 88581019564065 0 1 5 4 11 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                                            · rcases e24 G with r2_8|b2_8
                                              · exact Or.inl (fast9 71022923704080 1 5 4 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                                              · exact Or.inr (fast10 7322974124065 0 1 6 5 4 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 131942273423905 0 1 7 6 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 8350289519905 0 1 7 6 2 3 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                · exact Or.inr (fast10 7731823666465 0 1 7 6 2 3 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 7176950797345 0 1 6 2 3 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158881161434145 0 1 5 2 3 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_9 r9_11 (r11_0 G r0_11))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 132230862086400 2 3 8 9 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5))
                            · exact Or.inr (fast10 6619424922145 0 1 7 6 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 8066821560865 0 1 7 6 9 8 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · rcases e1 G with r0_3|b0_3
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 70851226540065 0 1 5 11 7 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                    · exact Or.inr (fast10 8066830961185 0 1 7 6 9 8 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                  · exact Or.inr (fast10 6619425909025 0 1 7 6 8 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
          · rcases e34 G with r3_10|b3_10
            · rcases e43 G with r5_7|b5_7
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 123353080353825 0 1 9 2 3 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 95211912065280 2 4 5 7 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_2 G r2_9))
                  · exact Or.inr (fast10 132376060037665 0 1 7 6 8 9 11 10 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_0 G b0_2))
              · exact Or.inr (fast10 169905521754145 0 1 7 5 4 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 132376059484705 0 1 7 6 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · rcases e41 G with r4_11|b4_11
          · rcases e58 G with r9_10|b9_10
            · rcases e21 G with r2_5|b2_5
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 130088270054160 1 5 2 3 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 148848805696545 0 1 5 2 3 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 132560748683520 2 3 7 6 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                    · exact Or.inr (fast10 7731819223585 0 1 7 6 5 4 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 11034650052385 0 1 7 6 4 5 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 b8_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 7113338624545 0 1 7 6 4 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 113284930181665 0 1 7 6 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · rcases e57 G with r8_11|b8_11
      · rcases e28 G with r3_4|b3_4
        · rcases e21 G with r2_5|b2_5
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 123516971139105 0 1 5 3 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
            · rcases e1 G with r0_3|b0_3
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 106134349320225 0 1 5 6 7 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                · exact Or.inr (fast10 8350294477345 0 1 7 6 5 4 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · exact Or.inr (fast10 7177763137825 0 1 7 6 4 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 11584405833505 0 1 7 6 4 5 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 11584399566625 0 1 7 6 4 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
      · exact Or.inr (fast10 130396079852065 0 1 7 6 4 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
  · rcases e20 G with r2_4|b2_4
    · rcases e59 G with r9_11|b9_11
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 141357846127905 0 1 5 4 2 3 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_0 G r0_9))
        · exact Or.inr (fast10 132668123840545 0 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 134729708142625 0 1 7 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
    · exact Or.inr (fast10 129764728310305 0 1 7 6 8 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))

theorem b910_777 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b0_10 : G.blue 0 10) (b6_8 : G.blue 6 8) (b3_9 : G.blue 3 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e41 G with r4_11|b4_11
  · rcases e46 G with r5_10|b5_10
    · rcases e15 G with r1_7|b1_7
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 71022923704080 1 5 4 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
        · rcases e12 G with r1_4|b1_4
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 92979065944080 1 4 5 10 11 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_1 G r1_9))
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 75868607311905 0 1 4 11 10 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e47 G with r5_11|b5_11
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 93013425680400 1 4 5 10 11 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_1 G r1_9))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 123799751250960 1 4 5 2 3 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                      · rcases e3 G with r0_5|b0_5
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 131943015601185 0 1 4 2 3 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 57176908527120 1 4 11 10 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6))
                            · exact Or.inr (fast10 169840237372705 0 1 6 4 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 57176308742160 1 4 11 10 6 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_1 G r1_5))
                          · exact Or.inr (fast10 113546195710465 0 2 3 9 8 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 88186692206625 0 1 9 8 11 4 5 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_0 G r0_7))
                        · exact Or.inr (fast10 11584119535105 0 7 6 4 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 169840224724225 0 6 4 5 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169621252944385 0 2 3 9 8 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e27 G with r2_11|b2_11
            · rcases e54 G with r7_10|b7_10
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 113251999302945 0 1 5 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 88614309868560 1 7 3 2 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e51 G with r6_11|b6_11
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 70950983001360 1 5 4 11 2 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_1 G r1_7))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 76519680967440 1 7 2 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_2 G r2_7) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 140739220161825 0 1 5 3 2 7 6 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_0 G r0_4))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 87962913380385 0 1 5 4 11 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 123735326606625 0 1 5 3 2 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 149053989991440 1 5 3 2 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 106173861016080 1 2 3 5 4 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_1 G r1_9))
                                        · exact Or.inr (fast10 11364642341665 0 1 2 3 9 8 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169896025749025 0 1 4 5 8 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 436379809825 0 1 4 5 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 95137887918625 0 1 4 6 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 573818762785 0 1 4 5 8 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 7178299873825 0 1 4 6 7 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 169758649710625 0 1 4 6 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e20 G with r2_4|b2_4
        · rcases e44 G with r5_8|b5_8
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 123147604346145 0 1 5 3 2 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 158482150290960 1 9 8 5 4 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_1 G r1_11))
              · exact Or.inr (fast10 169623123145345 0 2 3 9 8 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 11584399570465 0 1 7 6 4 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
    · rcases e5 G with r0_7|b0_7
      · rcases e10 G with r1_2|b1_2
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 106207834878480 1 2 3 5 4 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_1 G r1_9))
          · exact Or.inr (fast10 11293207048705 0 2 3 9 8 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 11364610884385 0 1 2 3 9 8 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
      · exact Or.inr (fast10 6896265736705 0 2 3 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
  · rcases e52 G with r7_8|b7_8
    · rcases e18 G with r1_10|b1_10
      · rcases e47 G with r5_11|b5_11
        · rcases e10 G with r1_2|b1_2
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 150660746392080 1 2 3 5 4 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_1 G r1_10))
            · rcases e42 G with r5_6|b5_6
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 150857881485840 1 2 9 8 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_1 G r1_10))
                · rcases e5 G with r0_7|b0_7
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 74322099044880 1 2 10 11 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_10 (r10_11 G) (r11_5 G r5_11) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 517817647905 0 1 2 3 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 148436491322145 0 1 2 3 5 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 225895802145 0 1 9 8 2 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e15 G with r1_7|b1_7
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 95075866509345 0 1 6 5 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 224690464545 0 1 9 8 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 444682220625 0 5 3 2 1 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) (r2_1 G r1_2) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e37 G with r4_7|b4_7
                                        · rcases e27 G with r2_11|b2_11
                                          · exact Or.inl (fast9 140962178295585 0 1 9 8 7 3 2 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                          · rcases e43 G with r5_7|b5_7
                                            · rcases e23 G with r2_7|b2_7
                                              · exact Or.inl (fast9 150784497968400 1 9 8 7 2 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_1 G r1_10))
                                              · exact Or.inr (fast10 169768011715585 0 6 7 2 3 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 11293457723905 0 2 3 9 8 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_0 G b0_10))
                                        · exact Or.inr (fast10 169623123669505 0 2 3 9 8 6 7 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_0 G b0_10))
                                  · rcases e35 G with r3_11|b3_11
                                    · exact Or.inl (fast9 71023564173840 1 2 3 11 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                                    · exact Or.inr (fast10 76308829254145 0 2 3 11 10 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 11502795196705 0 1 7 6 4 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 95137871206945 0 1 6 4 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 130041560707585 0 2 3 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 169621251961345 0 2 3 9 8 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169694275846945 0 1 2 3 9 8 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 169621252944385 0 2 3 9 8 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 74247200676385 0 1 10 11 4 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 169622872011265 0 2 3 9 8 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_778 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (r0_6 : G.red 0 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e38 G with r4_8|b4_8
  · exact Or.inl (fast9 225643425825 0 1 9 8 4 5 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_0 G r0_6))
  · rcases e21 G with r2_5|b2_5
    · rcases e32 G with r3_8|b3_8
      · exact Or.inl (fast9 371668841505 0 1 5 2 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
      · rcases e12 G with r1_4|b1_4
        · rcases e18 G with r1_10|b1_10
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 515551483425 0 1 4 5 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
            · rcases e3 G with r0_5|b0_5
              · exact Or.inl (fast9 345898186305 0 5 4 1 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (fast10 111069878628865 0 2 3 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 73703082138145 0 1 10 11 7 6 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 113285466921505 0 1 4 6 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
    · rcases e16 G with r1_8|b1_8
      · rcases e7 G with r0_9|b0_9
        · rcases e14 G with r1_6|b1_6
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 620173097025 0 4 5 1 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 619606136865 0 1 6 7 3 5 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
              · rcases e18 G with r1_10|b1_10
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 74285761001505 0 1 10 11 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 619606013985 0 1 6 7 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 3848447223585 0 1 10 4 5 3 2 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_0 G r0_6))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 74217191139105 0 1 10 11 5 3 2 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_0 G r0_6))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 74287767643425 0 1 10 11 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e35 G with r3_11|b3_11
                                · exact Or.inl (fast9 74182826153505 0 1 10 11 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                · rcases e53 G with r7_9|b7_9
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 483339228705 0 1 4 5 3 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 452987995425 0 1 5 3 2 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
                                      · rcases e59 G with r9_11|b9_11
                                        · exact Or.inl (fast9 74013174953505 0 1 10 11 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                        · rcases e34 G with r3_10|b3_10
                                          · rcases e54 G with r7_10|b7_10
                                            · exact Or.inl (fast9 6152124383265 0 1 5 3 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                            · exact Or.inr (fast10 149097192620545 0 2 5 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 149095499130145 0 1 4 5 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 76375407604225 0 2 3 11 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                              · rcases e33 G with r3_9|b3_9
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 111630649147425 0 1 5 3 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 111704348311665 0 6 7 3 10 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_1 G r1_11) r1_8 (r8_9 G) (r9_0 G r0_9))
                                      · exact Or.inr (fast10 57198069156385 0 1 11 10 8 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 74013174953505 0 1 10 11 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 92803909169665 0 2 3 10 11 9 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                · exact Or.inr (fast10 141035830915585 0 2 3 9 8 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 95211673895025 0 6 7 3 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_1 G r1_10) r1_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 76375659262465 0 2 3 11 10 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                · rcases e48 G with r6_8|b6_8
                  · rcases e53 G with r7_9|b7_9
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 483338245665 0 1 5 4 3 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                      · rcases e42 G with r5_6|b5_6
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 620140787745 0 1 6 5 4 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                          · rcases e59 G with r9_11|b9_11
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 111534012629025 0 1 5 4 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 149052599588385 0 1 6 5 3 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 111534012383265 0 1 5 3 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 452987995425 0 1 5 3 2 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_8 (r8_0 G r0_8))
                                    · rcases e49 G with r6_9|b6_9
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 345899300385 0 1 5 4 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 93022130287105 0 2 3 10 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 3961973527585 0 1 10 2 3 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_4 b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 426620520225 0 1 8 6 7 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
                              · exact Or.inr (fast10 109214452744225 0 1 10 8 9 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 73668729935905 0 1 10 11 7 6 5 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) b3_4 (b4_0 G b0_4))
                    · exact Or.inr (fast10 3661050153505 0 1 10 8 9 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                  · exact Or.inr (fast10 73698796636705 0 1 10 11 7 6 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
          · exact Or.inr (fast10 94589198797345 0 1 6 7 11 10 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
        · exact Or.inr (fast10 132668942713345 0 2 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 92373599652385 0 1 8 10 11 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))

theorem b910_779 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (b0_6 : G.blue 0 6) (r3_4 : G.red 3 4) (r5_9 : G.red 5 9) (r6_10 : G.red 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · exact Or.inl (fast9 167127498903585 0 1 5 4 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
  · rcases e57 G with r8_11|b8_11
    · exact Or.inl (fast9 130396366843920 1 5 3 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 10172498994465 0 1 5 9 2 3 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_0 G r0_10))
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 167333656024080 1 5 9 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
        · rcases e53 G with r7_9|b7_9
          · rcases e21 G with r2_5|b2_5
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 76418047484160 2 3 4 11 10 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_2 G r2_5))
              · rcases e32 G with r3_8|b3_8
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 57794776561680 1 5 11 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_1 G r1_9))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 95178742314000 1 5 3 2 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_1 G r1_9))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 10331411727120 1 5 2 3 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_1 G r1_10))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 149053989995280 1 5 2 3 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 371920499745 0 1 5 2 9 8 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 109214441708065 0 1 10 8 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 109215271616545 0 1 10 8 9 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 144399384209185 0 1 10 8 9 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · rcases e44 G with r5_8|b5_8
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 10309937087760 1 5 4 3 2 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_1 G r1_10))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 149053989995280 1 5 2 3 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_1 G r1_9))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 5017114671120 1 7 6 10 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_1 G r1_9))
                          · exact Or.inr (fast10 109367051786785 0 1 10 5 4 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 106069385124385 0 1 7 6 4 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 52812083272225 0 1 11 7 6 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · rcases e52 G with r7_8|b7_8
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 6152375189520 1 5 4 3 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                · exact Or.inr (fast10 63772839811105 0 1 11 7 6 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 57197817498145 0 1 11 10 8 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 57794776561680 1 5 11 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_1 G r1_9))
            · exact Or.inr (fast10 64362069164065 0 1 11 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))

theorem b910_780 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (_b0_6 : G.blue 0 6) (r3_4 : G.red 3 4) (r5_9 : G.red 5 9) (_b6_10 : G.blue 6 10) (r6_11 : G.red 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · exact Or.inl (fast9 150634824486945 0 1 5 4 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
  · rcases e9 G with r0_11|b0_11
    · exact Or.inl (fast9 158606568744225 0 1 5 9 2 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
    · rcases e18 G with r1_10|b1_10
      · exact Or.inl (fast9 150840981607440 1 5 9 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
      · rcases e44 G with r5_8|b5_8
        · rcases e21 G with r2_5|b2_5
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 132561315578640 1 5 2 3 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 123799582294800 1 5 2 3 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
              · rcases e3 G with r0_5|b0_5
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 53327732696865 0 1 11 6 7 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 74287450978320 1 5 10 11 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_1 G r1_9))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 113457023189025 0 1 9 7 6 11 10 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_0 G r0_5))
                        · exact Or.inr (fast10 61573816556065 0 1 11 7 6 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 179810790080545 0 1 10 5 4 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 109150028234785 0 1 10 9 8 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · rcases e53 G with r7_9|b7_9
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 111671416930320 1 5 4 3 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_1 G r1_9))
              · exact Or.inr (fast10 179222952232225 0 1 10 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 3661050153505 0 1 10 8 9 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 132561315774480 1 5 4 3 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
          · exact Or.inr (fast10 179519304957985 0 1 10 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))

theorem b910_781 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (b0_6 : G.blue 0 6) (r3_4 : G.red 3 4) (r5_9 : G.red 5 9) (b6_10 : G.blue 6 10) (_b6_11 : G.blue 6 11) (r1_4 : G.red 1 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e48 G with r6_8|b6_8
  · rcases e5 G with r0_7|b0_7
    · exact Or.inl (fast9 444931982625 0 1 4 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 654566380560 1 4 5 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
      · rcases e16 G with r1_8|b1_8
        · exact Or.inl (fast9 315549181200 1 4 5 9 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_1 G r1_8))
        · exact Or.inr (fast10 92373599652385 0 1 8 10 11 7 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
  · rcases e3 G with r0_5|b0_5
    · rcases e57 G with r8_11|b8_11
      · rcases e54 G with r7_10|b7_10
        · exact Or.inl (fast9 94783226806305 0 1 9 8 11 10 7 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) r3_5 (r5_0 G r0_5))
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 151075474851105 0 1 4 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 94781347759905 0 1 9 8 11 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 (r5_0 G r0_5))
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 74101080229665 0 1 10 11 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 141179879638305 0 1 4 3 2 9 8 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_0 G r0_5))
                · rcases e33 G with r3_9|b3_9
                  · rcases e16 G with r1_8|b1_8
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 111630504640545 0 1 4 3 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e7 G with r0_9|b0_9
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 92865792540705 0 1 4 10 11 8 9 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_5 (r5_0 G r0_5))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 619608233505 0 1 6 7 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 96758154107425 0 1 6 7 11 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 93084967186945 0 2 3 10 11 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 144038614680865 0 1 10 3 2 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 111630504640545 0 1 4 3 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                      · exact Or.inr (fast10 131954354002465 0 1 8 6 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 74248542525985 0 1 10 11 7 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · rcases e15 G with r1_7|b1_7
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 207862920225 0 1 9 2 6 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_0 G r0_5))
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 589755017025 0 5 4 1 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e46 G with r5_10|b5_10
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 132353721845025 0 1 4 3 2 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                · rcases e34 G with r3_10|b3_10
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167538091836705 0 1 4 3 2 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 361592550945 0 1 7 8 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 76416067790625 0 1 4 11 10 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e18 G with r1_10|b1_10
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 516848566305 0 1 4 3 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 94764168410145 0 1 9 2 11 10 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 4914257352225 0 1 7 10 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 57690010179105 0 1 11 10 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 516277949985 0 1 7 6 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 59671993948705 0 1 11 9 8 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 184272971379745 0 1 3 2 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 516277949985 0 1 7 6 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                              · exact Or.inr (fast10 109214441708065 0 1 10 8 9 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · rcases e11 G with r1_3|b1_3
                            · rcases e19 G with r1_11|b1_11
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 344479790625 0 1 7 6 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 167538678842640 1 7 6 3 2 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_1 G r1_11))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 57724370249505 0 1 11 10 4 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 185844652061185 0 2 3 6 7 8 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                              · rcases e33 G with r3_9|b3_9
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 413199259425 0 1 7 6 3 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 57206372895265 0 1 11 10 6 7 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 52804346747425 0 1 11 4 5 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 53283537586465 0 1 11 4 5 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 176574787105825 0 1 3 2 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                  · rcases e16 G with r1_8|b1_8
                    · rcases e44 G with r5_8|b5_8
                      · rcases e39 G with r4_9|b4_9
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 132147563484705 0 1 9 4 3 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 482170394145 0 1 6 7 3 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 97200528988705 0 1 6 7 11 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 93022130287105 0 2 3 10 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 92403664433665 0 2 3 10 11 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 97046514145825 0 1 8 9 11 7 6 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 443196917025 0 1 7 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                · rcases e30 G with r3_6|b3_6
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 619920455745 0 5 4 1 7 6 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 95284981400065 0 2 6 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 113294065611265 0 2 3 6 7 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_0 G b0_8))
        · rcases e34 G with r3_10|b3_10
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167469369226785 0 1 4 5 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e44 G with r5_8|b5_8
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 76416067790625 0 1 4 11 10 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e33 G with r3_9|b3_9
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 516848566305 0 1 4 3 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 516529608225 0 1 6 7 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57690010179105 0 1 11 10 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 10329400772385 0 1 4 5 8 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                              · rcases e43 G with r5_7|b5_7
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 509230666785 0 1 4 2 3 8 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_0 G r0_7))
                                  · rcases e21 G with r2_5|b2_5
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 207862920225 0 1 9 2 6 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_0 G r0_5))
                                      · rcases e35 G with r3_11|b3_11
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 95210842506000 1 4 2 3 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_1 G r1_9))
                                          · exact Or.inr (fast10 183988690419745 0 1 7 6 9 8 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_0 G b0_11))
                                        · exact Or.inr (fast10 148804309391905 0 1 7 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 130038785116705 0 1 6 9 8 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                · exact Or.inr (fast10 186333771661345 0 1 7 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 113284930181665 0 1 7 6 4 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 148804309944865 0 1 7 6 9 8 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_0 G b0_2))
                  · exact Or.inr (fast10 106133809633825 0 1 7 6 4 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · rcases e33 G with r3_9|b3_9
                · rcases e20 G with r2_4|b2_4
                  · rcases e58 G with r9_10|b9_10
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 113799463126305 0 1 4 3 2 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_0 G r0_5))
                      · exact Or.inr (fast10 167156711229985 0 1 7 6 4 5 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                    · exact Or.inr (fast10 186398164713505 0 1 7 6 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 111081620572705 0 1 7 6 10 11 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                · exact Or.inr (fast10 580699658785 0 1 7 6 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · rcases e59 G with r9_11|b9_11
            · rcases e38 G with r4_8|b4_8
              · rcases e21 G with r2_5|b2_5
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 580954509345 0 1 6 7 3 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 362397530145 0 1 4 8 9 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_0 G r0_5))
                    · exact Or.inr (fast10 132311886633505 0 1 6 7 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 75867284399905 0 1 7 11 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 131968037919265 0 1 7 6 4 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 132376059484705 0 1 7 6 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
    · rcases e32 G with r3_8|b3_8
      · rcases e35 G with r3_11|b3_11
        · rcases e8 G with r0_10|b0_10
          · exact Or.inl (fast9 150976694810145 0 1 4 5 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e54 G with r7_10|b7_10
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167402527548705 0 1 5 9 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 113458156688400 1 5 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                · rcases e21 G with r2_5|b2_5
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 131943815669025 0 1 4 5 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 95178491838480 1 4 5 3 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_1 G r1_9))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 132218692461840 1 4 5 9 2 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7))
                        · exact Or.inr (fast10 76374059057185 0 1 7 11 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e38 G with r4_8|b4_8
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 132287413051425 0 1 4 5 9 3 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 167402527679760 1 4 5 9 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_1 G r1_11))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 95178491838480 1 4 5 3 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_1 G r1_9))
                              · exact Or.inr (fast10 57608523745825 0 1 11 10 8 9 6 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                            · exact Or.inr (fast10 95138955722785 0 1 6 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 94589198797345 0 1 6 7 11 10 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                    · exact Or.inr (fast10 11583582664225 0 1 6 4 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
            · rcases e33 G with r3_9|b3_9
              · rcases e24 G with r2_8|b2_8
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 158699046012705 0 1 4 5 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 654281164560 1 4 5 3 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_1 G r1_9))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 150929449055760 1 4 5 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 582240917025 0 1 4 5 3 2 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 509107914000 1 4 5 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 383867123745 0 1 4 5 9 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_0 G r0_8))
                                · rcases e58 G with r9_10|b9_10
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 435814544400 1 4 3 2 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_1 G r1_5))
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 132577052812560 1 5 4 8 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
                                      · rcases e1 G with r0_3|b0_3
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 508958053665 0 1 4 5 2 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 94589198797345 0 1 6 7 11 10 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 113285477769985 0 3 2 6 7 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e1 G with r0_3|b0_3
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 482735265825 0 1 4 5 6 7 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e41 G with r4_11|b4_11
                                          · rcases e26 G with r2_10|b2_10
                                            · exact Or.inl (fast9 148777671562785 0 1 4 5 9 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                            · rcases e34 G with r3_10|b3_10
                                              · exact Or.inl (fast9 57754434819600 1 4 11 10 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_1 G r1_5))
                                              · rcases e20 G with r2_4|b2_4
                                                · exact Or.inl (fast9 508957070625 0 1 5 4 2 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_0 G r0_3))
                                                · exact Or.inr (fast10 9457572869665 0 1 6 5 4 2 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 144334366769185 0 1 10 9 8 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                      · rcases e21 G with r2_5|b2_5
                                        · rcases e15 G with r1_7|b1_7
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 363335131920 1 3 2 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_1 G r1_7))
                                            · rcases e41 G with r4_11|b4_11
                                              · exact Or.inl (fast9 70950982997520 1 5 4 11 3 2 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_1 G r1_7))
                                              · exact Or.inr (fast10 144334366769185 0 1 10 9 8 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 76309623515425 0 1 7 11 10 9 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 3594997180705 0 1 10 9 8 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 132604514808865 0 1 3 2 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 74111148163105 0 1 10 11 7 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 95138955723265 0 2 6 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · rcases e58 G with r9_10|b9_10
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167606808172065 0 1 4 5 3 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 113838112591905 0 1 4 5 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 111325560214305 0 1 2 9 10 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 148846392152865 0 1 2 4 5 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 95041589755920 1 4 5 3 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7))
                                  · exact Or.inr (fast10 131980929075745 0 1 7 6 4 5 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_0 G b0_2))
                                · exact Or.inr (fast10 95221442609665 0 2 4 5 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 111069878625025 0 3 2 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 111069878616865 0 1 2 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 111340461556225 0 2 8 9 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 6895446864385 0 2 3 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · rcases e58 G with r9_10|b9_10
          · rcases e10 G with r1_2|b1_2
            · rcases e9 G with r0_11|b0_11
              · exact Or.inl (fast9 167606810395425 0 1 2 3 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e49 G with r6_9|b6_9
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 483593110305 0 1 2 3 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 10475430765345 0 1 2 4 5 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 167632577974800 1 2 4 5 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_1 G r1_11))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 443548250640 1 2 3 7 6 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4))
                          · exact Or.inr (fast10 75894915346945 0 2 3 11 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 113286895064065 0 5 4 2 3 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 76373253763585 0 2 3 11 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 94588210070305 0 1 2 3 11 10 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 76308829254145 0 2 3 11 10 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 111069878628865 0 2 3 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_782 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (b0_6 : G.blue 0 6) (r3_4 : G.red 3 4) (r5_9 : G.red 5 9) (b6_10 : G.blue 6 10) (b6_11 : G.blue 6 11) (b1_4 : G.blue 1 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · rcases e43 G with r5_7|b5_7
    · rcases e9 G with r0_11|b0_11
      · rcases e54 G with r7_10|b7_10
        · exact Or.inl (fast9 167402527548705 0 1 5 9 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 167559562282785 0 1 5 3 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 167331933606945 0 1 9 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e35 G with r3_11|b3_11
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 158743152068385 0 1 5 7 6 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                · rcases e24 G with r2_8|b2_8
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 158763469539105 0 1 5 4 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 150995850168865 0 1 4 8 9 6 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                  · exact Or.inr (fast10 6087701105185 0 1 4 5 10 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
              · exact Or.inr (fast10 146237634606625 0 1 4 5 10 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
      · rcases e33 G with r3_9|b3_9
        · rcases e8 G with r0_10|b0_10
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 151066887866145 0 1 5 3 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 151075477800225 0 1 5 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 150907974542625 0 1 5 9 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e53 G with r7_9|b7_9
                  · rcases e35 G with r3_11|b3_11
                    · exact Or.inl (fast9 150977767306785 0 1 5 7 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 10310189597985 0 1 5 3 2 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_0 G r0_10))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 10103181238305 0 1 9 6 7 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 146237030636065 0 1 4 5 10 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 148803504282145 0 1 4 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 167569558538785 0 1 4 6 7 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · rcases e24 G with r2_8|b2_8
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 654280181520 1 5 4 3 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_1 G r1_9))
              · rcases e53 G with r7_9|b7_9
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 509106930960 1 5 4 3 2 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 582239933985 0 1 5 4 3 2 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                    · rcases e35 G with r3_11|b3_11
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 370444699425 0 1 5 7 9 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_0 G r0_4))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 93012619192080 1 5 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 646513181985 0 1 5 3 2 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e47 G with r5_11|b5_11
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 74287909589025 0 1 10 11 3 4 5 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_7 r7_9 (r9_0 G r0_9))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 95210838181665 0 1 5 3 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 76519140517665 0 1 5 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 654247487265 0 1 5 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 167128540083745 0 1 4 5 6 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                · rcases e49 G with r6_9|b6_9
                                  · rcases e34 G with r3_10|b3_10
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 3919030075425 0 1 10 3 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 443542444065 0 1 5 7 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 94560017688865 0 1 4 5 11 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 96759007386145 0 1 4 5 11 6 7 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 99546189463585 0 1 4 5 11 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 57765000126720 2 3 11 10 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8))
                                · exact Or.inr (fast10 132668943695905 0 1 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · rcases e11 G with r1_3|b1_3
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 95193664004880 1 3 2 8 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_1 G r1_9))
                                    · rcases e34 G with r3_10|b3_10
                                      · rcases e30 G with r3_6|b3_6
                                        · exact Or.inl (fast9 130396081639440 1 5 7 6 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 r5_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                        · exact Or.inr (fast10 111052692101665 0 1 4 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                                      · exact Or.inr (fast10 181421973137185 0 1 4 5 10 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 146962880069665 0 1 4 5 10 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 9522034127905 0 1 3 2 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e46 G with r5_10|b5_10
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 590142001185 0 1 5 4 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e7 G with r0_9|b0_9
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 57827444942625 0 1 11 10 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 646261523745 0 1 5 3 2 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                                  · exact Or.inr (fast10 148461249075745 0 1 4 6 7 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 132667312137505 0 1 4 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 146237030636065 0 1 4 5 10 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 148803504282145 0 1 4 6 9 8 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                · rcases e47 G with r5_11|b5_11
                  · rcases e34 G with r3_10|b3_10
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 653678438160 1 6 7 5 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 148657417512225 0 1 9 8 2 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                        · exact Or.inr (fast10 186334557962305 0 5 4 1 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 9239884175905 0 1 4 6 7 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 99546441121825 0 1 4 5 11 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
            · rcases e49 G with r6_9|b6_9
              · rcases e1 G with r0_3|b0_3
                · rcases e21 G with r2_5|b2_5
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 413478258465 0 1 5 7 6 9 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_0 G r0_4))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 590141740065 0 1 5 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e54 G with r7_10|b7_10
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 57755773734945 0 1 11 10 7 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 113458008133665 0 1 9 5 4 11 10 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_0 G r0_3))
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 111631571914785 0 1 5 7 10 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                · rcases e47 G with r5_11|b5_11
                                  · exact Or.inl (fast9 76417789366305 0 1 5 11 10 7 6 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_0 G r0_3))
                                  · rcases e23 G with r2_7|b2_7
                                    · exact Or.inl (fast9 516842099745 0 1 5 2 7 6 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 94603218979105 0 1 4 5 11 10 6 7 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) b2_8 (b8_0 G b0_8))
                          · rcases e35 G with r3_11|b3_11
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 148640233853985 0 1 9 2 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 148847547420705 0 1 5 7 6 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                · exact Or.inr (fast10 113839517665825 0 1 4 6 7 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                            · exact Or.inr (fast10 129786731268385 0 1 4 6 7 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_0 G b0_8))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 516842099745 0 1 5 2 7 6 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                        · exact Or.inr (fast10 185840957589025 0 1 4 5 8 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_2 G b2_8) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 148462427637025 0 1 4 5 2 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 113285466925345 0 1 4 6 7 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
              · rcases e47 G with r5_11|b5_11
                · rcases e34 G with r3_10|b3_10
                  · rcases e42 G with r5_6|b5_6
                    · rcases e5 G with r0_7|b0_7
                      · exact Or.inl (fast9 208716321825 0 1 9 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 207895483425 0 1 9 2 3 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e21 G with r2_5|b2_5
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 371635295265 0 1 5 2 9 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 132310765704225 0 1 5 2 9 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                  · rcases e44 G with r5_8|b5_8
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 516525430305 0 1 6 7 5 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 57690006001185 0 1 11 10 5 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                        · rcases e39 G with r4_9|b4_9
                                          · rcases e41 G with r4_11|b4_11
                                            · exact Or.inl (fast9 132302176161825 0 1 5 8 9 4 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                            · rcases e35 G with r3_11|b3_11
                                              · rcases e54 G with r7_10|b7_10
                                                · exact Or.inl (fast9 9004236705825 0 1 9 4 5 6 7 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_0 G r0_3))
                                                · exact Or.inr (fast10 76456441088545 0 1 4 11 10 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 169694225205025 0 1 4 6 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (fast9 516808545825 0 1 5 6 7 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 186115831301665 0 1 4 9 8 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 169760851689505 0 1 4 5 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 181928779251745 0 1 4 5 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 176431221114145 0 1 4 5 2 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 113285466925345 0 1 4 6 7 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 131981748931105 0 1 4 5 6 7 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_0 G b0_2))
                  · exact Or.inr (fast10 186186899621665 0 1 4 6 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 88551073188385 0 1 4 5 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
        · exact Or.inr (fast10 95137887918625 0 1 4 6 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · rcases e49 G with r6_9|b6_9
      · rcases e24 G with r2_8|b2_8
        · rcases e34 G with r3_10|b3_10
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167402343002145 0 1 5 9 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e7 G with r0_9|b0_9
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 95176478717985 0 1 5 4 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_0 G r0_9))
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 111703512598305 0 1 5 3 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 637671597345 0 1 5 8 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 620491986465 0 1 5 4 3 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                        · exact Or.inr (fast10 129766434998305 0 1 4 5 8 10 11 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 158763638290465 0 1 4 5 8 9 3 2 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_6 G b6_11) (b6_0 G b0_6))
              · exact Or.inr (fast10 132668692037665 0 1 4 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 131942842604065 0 1 4 5 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 131981497272865 0 1 4 5 7 6 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_0 G b0_2))
      · exact Or.inr (fast10 113904047030305 0 1 4 5 7 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
  · exact Or.inr (fast10 113285466921505 0 1 4 6 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_783 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (b0_6 : G.blue 0 6) (r3_4 : G.red 3 4) (b5_9 : G.blue 5 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e15 G with r1_7|b1_7
  · rcases e35 G with r3_11|b3_11
    · rcases e12 G with r1_4|b1_4
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 444935062800 1 4 5 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7))
        · rcases e20 G with r2_4|b2_4
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 113252250113040 1 5 4 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150839258084385 0 1 9 2 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e32 G with r3_8|b3_8
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 436345128720 1 4 5 3 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_1 G r1_7))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e51 G with r6_11|b6_11
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 132561313612560 1 4 2 3 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 129744927605520 1 4 2 3 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 74287449012240 1 4 10 11 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_1 G r1_9))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 129744925508880 1 4 5 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7))
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 88615745110800 1 4 2 3 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_1 G r1_9))
                                  · rcases e2 G with r0_4|b0_4
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 87987573061665 0 1 7 6 11 8 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) r2_4 (r4_0 G r0_4))
                                      · rcases e18 G with r1_10|b1_10
                                        · exact Or.inl (fast9 74174085814305 0 1 10 11 3 8 9 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_0 G r0_4))
                                        · exact Or.inr (fast10 3743220501025 0 1 10 4 5 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 95138954740225 0 2 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 589823108880 1 4 5 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 590140888080 1 5 4 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
                            · rcases e2 G with r0_4|b0_4
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 130030135510305 0 1 8 9 2 10 11 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_0 G r0_4))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 111338437834785 0 1 8 9 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 589221480225 0 1 7 3 5 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 74330155713025 0 2 10 11 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 95138954740225 0 2 6 7 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 169614824046625 0 1 8 9 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 64361250291745 0 1 11 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · rcases e18 G with r1_10|b1_10
                  · rcases e41 G with r4_11|b4_11
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 150634823373840 1 5 4 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_1 G r1_10))
                      · exact Or.inr (fast10 169685708911105 0 2 3 8 9 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 141100856062465 0 2 3 8 9 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 3814004726305 0 1 10 6 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 148806025019905 0 2 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 148806025019425 0 1 4 5 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 76373285220865 0 2 3 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
  · exact Or.inr (fast10 76374090514465 0 1 7 11 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))

theorem b910_784 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (_r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r2_9 : G.red 2 9) (b0_6 : G.blue 0 6) (b3_4 : G.blue 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · rcases e39 G with r4_9|b4_9
    · rcases e44 G with r5_8|b5_8
      · rcases e7 G with r0_9|b0_9
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 637352835105 0 1 5 8 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
          · rcases e19 G with r1_11|b1_11
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 57794774464545 0 1 11 10 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
              · rcases e51 G with r6_11|b6_11
                · exact Or.inl (fast9 53396450598945 0 1 11 6 7 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 57794430001185 0 1 11 10 7 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 57793087825185 0 1 11 10 2 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e47 G with r5_11|b5_11
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 111669962883105 0 1 7 3 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 451819291920 1 6 7 3 2 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_1 G r1_8))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 106172404745505 0 1 7 3 2 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                                · rcases e45 G with r5_9|b5_9
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 57794695821345 0 1 11 10 5 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 94559131965985 0 1 6 7 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 9238530529825 0 1 6 4 5 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 131943061821985 0 1 6 4 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 451785737505 0 1 7 3 2 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 113294951330305 0 2 3 4 5 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_0 G b0_8))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 633058916385 0 1 8 5 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                        · exact Or.inr (fast10 92359890606625 0 1 7 10 11 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 633058916385 0 1 8 5 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 57196188047905 0 1 11 10 8 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 132668939579905 0 2 3 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 148462428762625 0 2 3 4 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 148806020903425 0 2 3 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
  · exact Or.inr (fast10 92373590252065 0 1 8 10 11 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_785 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (b2_9 : G.blue 2 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e14 G with r1_6|b1_6
    · rcases e44 G with r5_8|b5_8
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 31197845025 0 1 6 7 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
        · rcases e18 G with r1_10|b1_10
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 73668982566945 0 1 10 11 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 443514703905 0 1 6 7 3 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
              · rcases e21 G with r2_5|b2_5
                · rcases e45 G with r5_9|b5_9
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 150664002946320 1 6 7 3 2 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_8 r8_11 (r11_10 G) (r10_1 G r1_10))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e3 G with r0_5|b0_5
                        · rcases e27 G with r2_11|b2_11
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 225042266145 0 1 9 8 6 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_0 G r0_5))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 224689481505 0 1 9 8 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 74218923386145 0 1 10 11 2 3 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 r7_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 131942528865825 0 1 6 7 3 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                  · exact Or.inr (fast10 167376040894720 2 3 9 7 6 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 151114974512400 1 6 7 3 2 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_9 r9_11 (r11_10 G) (r10_1 G r1_10))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 225042266145 0 1 9 8 6 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_0 G r0_5))
                              · rcases e15 G with r1_7|b1_7
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 35491763745 0 1 6 7 3 2 5 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_8 (r8_4 G r4_8) (r4_0 G r0_4))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 9897336001665 0 4 5 2 3 7 6 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 169623408751105 0 2 3 9 8 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 130314475182625 0 1 7 6 8 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 130038870127105 0 2 3 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 106134346373665 0 1 4 6 7 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 150884185350400 2 3 9 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                · exact Or.inr (fast10 111276037054720 2 3 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast9 580951560225 0 1 6 7 3 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
            · exact Or.inr (fast10 74257132882465 0 1 10 11 7 6 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
      · rcases e34 G with r3_10|b3_10
        · rcases e19 G with r1_11|b1_11
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 150634539139185 0 4 5 3 7 6 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_1 G r1_6) r1_11 (r11_10 G) (r10_0 G r0_10))
            · exact Or.inr (fast10 169550399537665 0 2 9 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 53430558525985 0 1 11 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
        · exact Or.inr (fast10 74394580230400 2 3 10 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
    · rcases e47 G with r5_11|b5_11
      · rcases e33 G with r3_9|b3_9
        · rcases e1 G with r0_3|b0_3
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 225041805345 0 1 9 8 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
            · rcases e34 G with r3_10|b3_10
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 94781347295265 0 1 9 8 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                · rcases e46 G with r5_10|b5_10
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 76381702152225 0 1 5 11 10 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 224689481505 0 1 9 8 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 132147560662305 0 1 9 3 2 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                          · exact Or.inr (fast10 95211959552545 0 1 6 7 11 10 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                      · exact Or.inr (fast10 94589198797345 0 1 6 7 11 10 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                  · exact Or.inr (fast10 130395262945825 0 1 6 4 5 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
              · rcases e44 G with r5_8|b5_8
                · rcases e43 G with r5_7|b5_7
                  · rcases e12 G with r1_4|b1_4
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 94560269340705 0 1 4 5 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 123352912576545 0 1 9 3 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 129948539503905 0 1 9 3 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 76456326623265 0 1 5 11 10 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 589571323425 0 1 5 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 88549345162785 0 1 4 5 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 590142984225 0 1 4 5 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e19 G with r1_11|b1_11
                                        · rcases e40 G with r4_10|b4_10
                                          · exact Or.inl (fast9 92947393769505 0 1 4 10 11 5 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_0 G r0_8))
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 53291959018785 0 1 11 5 2 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 53285516316705 0 1 11 5 4 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_0 G r0_3))
                                              · exact Or.inr (fast10 8067082619425 0 1 6 7 9 8 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 62016190454305 0 1 11 7 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                    · rcases e3 G with r0_5|b0_5
                                      · rcases e42 G with r5_6|b5_6
                                        · exact Or.inl (fast9 590109437985 0 1 4 5 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
                                        · exact Or.inr (fast10 74394579247360 2 3 10 11 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9))
                                      · exact Or.inr (fast10 6014089365025 0 1 6 7 10 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_2 G b2_10) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 95220549056545 0 1 6 7 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 113903942175265 0 1 4 6 7 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                  · exact Or.inr (fast10 131943061821985 0 1 6 4 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 74394580230400 2 3 10 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
          · exact Or.inr (fast10 95138944690465 0 1 6 7 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 95138944686625 0 1 6 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 113902588529185 0 1 6 4 5 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
  · rcases e42 G with r5_6|b5_6
    · rcases e10 G with r1_2|b1_2
      · rcases e3 G with r0_5|b0_5
        · rcases e33 G with r3_9|b3_9
          · rcases e12 G with r1_4|b1_4
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 362799981345 0 1 2 8 9 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
              · rcases e57 G with r8_11|b8_11
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 94783226806305 0 1 9 8 11 10 7 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) r3_5 (r5_0 G r0_5))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 130395295199760 1 2 3 5 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 53139358113825 0 1 11 8 9 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e1 G with r0_3|b0_3
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 92865792344865 0 1 2 10 11 8 9 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) r3_5 (r5_0 G r0_5))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 371389907745 0 1 2 3 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                              · exact Or.inr (fast10 57619285411105 0 1 11 10 2 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                          · exact Or.inr (fast10 59954606156065 0 1 11 7 6 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 53430558525985 0 1 11 7 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                · rcases e46 G with r5_10|b5_10
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 131942847628065 0 1 2 3 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 371389907745 0 1 2 3 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 9021135286305 0 1 9 8 6 7 3 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_10 (r10_5 G r5_10) (r5_0 G r0_5))
                          · rcases e47 G with r5_11|b5_11
                            · rcases e18 G with r1_10|b1_10
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 362800177185 0 1 4 8 9 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 590109437985 0 1 4 5 6 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 76074483474465 0 1 9 11 10 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 150634543203105 0 1 2 3 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e11 G with r1_3|b1_3
                                        · rcases e35 G with r3_11|b3_11
                                          · rcases e15 G with r1_7|b1_7
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 148778549010465 0 1 7 6 9 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_3 G r3_9) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                              · rcases e28 G with r3_4|b3_4
                                                · rcases e22 G with r2_6|b2_6
                                                  · exact Or.inl (fast9 148435488498465 0 1 2 6 7 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                                  · rcases e44 G with r5_8|b5_8
                                                    · exact Or.inl (fast9 151067476127760 1 7 6 5 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_1 G r1_10))
                                                    · exact Or.inr (fast10 169550399537665 0 2 9 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                                · exact Or.inr (fast10 169906306036225 0 2 3 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                            · rcases e40 G with r4_10|b4_10
                                              · exact Or.inl (fast9 92360999657505 0 1 4 10 11 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                              · exact Or.inr (fast10 130396079852065 0 1 7 6 4 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 169759706613505 0 4 6 7 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 169348530844705 0 1 3 2 8 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_4 G b4_8) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e44 G with r5_8|b5_8
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 111566079935265 0 1 2 3 10 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 148435522044705 0 1 2 3 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                        · rcases e35 G with r3_11|b3_11
                                          · rcases e54 G with r7_10|b7_10
                                            · exact Or.inl (fast9 94560022709025 0 1 2 3 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                            · rcases e38 G with r4_8|b4_8
                                              · exact Or.inl (fast9 362800177185 0 1 4 8 9 3 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                              · exact Or.inr (fast10 74321557391905 0 1 10 11 7 6 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 144544238705185 0 1 10 6 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 74248794188065 0 1 10 11 6 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 73699039025185 0 1 10 11 6 7 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_0 G b0_4))
                                · exact Or.inr (fast10 74320205711905 0 1 10 11 6 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                            · rcases e19 G with r1_11|b1_11
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 57588944228385 0 1 11 10 3 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150634219198065 0 5 6 7 3 2 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_1 G r1_2) r1_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169614005174785 0 2 8 9 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 53431377398305 0 1 11 5 4 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e44 G with r5_8|b5_8
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 167495980826640 1 6 7 3 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_1 G r1_11))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 580985106960 1 2 3 7 6 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_1 G r1_4))
                                · exact Or.inr (fast10 132310813153825 0 1 6 4 9 8 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 92395326288385 0 2 3 10 11 6 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 57206968571425 0 1 11 10 3 2 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 444936179745 0 1 4 5 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                      · exact Or.inr (fast10 132166438224385 0 2 9 8 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 94784181502465 0 2 9 8 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 113903942175265 0 1 4 6 7 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
          · exact Or.inr (fast10 130041023967745 0 2 3 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
        · exact Or.inr (fast10 111276037046785 0 2 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 130041023955745 0 1 2 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
    · exact Or.inr (fast10 111276036063745 0 2 9 8 10 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))

theorem b910_786 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r0_11 : G.red 0 11) (r7_9 : G.red 7 9) (r7_11 : G.red 7 11) (b2_4 : G.blue 2 4) (r7_10 : G.red 7 10) (_b2_8 : G.blue 2 8) (b4_8 : G.blue 4 8) (r6_11 : G.red 6 11) (r3_4 : G.red 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e26 G with r2_10|b2_10
  · exact Or.inl (fast9 166028406707745 0 1 5 4 3 2 10 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_7 G r7_10) r7_11 (r11_0 G r0_11))
  · rcases e19 G with r1_11|b1_11
    · rcases e44 G with r5_8|b5_8
      · exact Or.inl (fast9 158555165847585 0 1 9 8 5 4 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_7 r7_11 (r11_0 G r0_11))
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 158812861650465 0 1 5 4 3 2 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 158838631452705 0 1 5 4 3 8 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
          · rcases e59 G with r9_11|b9_11
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 158331942753825 0 1 5 4 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 141357695127585 0 1 5 4 3 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                · rcases e15 G with r1_7|b1_7
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 158331691095585 0 1 5 4 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e47 G with r5_11|b5_11
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 106173861999120 1 2 3 4 5 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_1 G r1_9))
                          · exact Or.inr (fast10 727014867745 0 1 2 7 6 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 132668123841025 0 2 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 9521998358305 0 1 6 4 5 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 726729778465 0 1 7 6 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150634824486945 0 1 5 4 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 158331691095585 0 1 5 4 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                · exact Or.inr (fast10 169905490297345 0 2 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e33 G with r3_9|b3_9
      · exact Or.inl (fast9 158744007954465 0 1 5 4 3 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_0 G r0_11))
      · exact Or.inr (fast10 57608405350945 0 1 11 10 8 9 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))

theorem b910_787 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r0_11 : G.red 0 11) (r7_9 : G.red 7 9) (r7_11 : G.red 7 11) (b2_4 : G.blue 2 4) (r7_10 : G.red 7 10) (b2_8 : G.blue 2 8) (b4_8 : G.blue 4 8) (r6_11 : G.red 6 11) (b3_4 : G.blue 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · rcases e21 G with r2_5|b2_5
    · rcases e39 G with r4_9|b4_9
      · exact Or.inl (fast9 167471347925025 0 1 5 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
      · rcases e19 G with r1_11|b1_11
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 167488527532065 0 1 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 158836617925665 0 1 5 2 3 8 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_0 G r0_11))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 207576721185 0 1 9 6 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
              · rcases e18 G with r1_10|b1_10
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 161630362301985 0 1 10 4 5 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 158744259351585 0 1 5 2 3 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 158881161434145 0 1 5 2 3 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_9 r9_11 (r11_0 G r0_11))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 111640276120080 1 2 3 7 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_1 G r1_8))
                          · exact Or.inr (fast10 151139905061665 0 1 2 3 5 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                        · exact Or.inr (fast10 130305017354785 0 1 8 5 4 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 158881161434145 0 1 5 2 3 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_9 r9_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 74045243955745 0 1 10 11 9 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 57608405228065 0 1 11 10 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · rcases e40 G with r4_10|b4_10
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 167488527532065 0 1 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 111602966986785 0 1 5 4 10 11 6 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_7 G r7_9) (r7_0 G r0_7))
          · rcases e35 G with r3_11|b3_11
            · exact Or.inl (fast9 92979467608080 1 5 4 10 11 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) r6_9 (r9_1 G r1_9))
            · exact Or.inr (fast10 75894915346945 0 2 3 11 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e52 G with r7_8|b7_8
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 167471347925025 0 1 5 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e50 G with r6_10|b6_10
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 158837956952865 0 1 2 3 7 8 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_0 G r0_11))
              · rcases e35 G with r3_11|b3_11
                · rcases e5 G with r0_7|b0_7
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 158692434542625 0 1 5 8 9 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_0 G r0_11))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 167333335164705 0 1 9 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 88478846287905 0 1 5 4 11 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 167560753446945 0 1 5 7 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 132166226829345 0 1 9 8 7 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                            · exact Or.inr (fast10 444974056225 0 1 2 3 4 9 8 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_5 G b5_8) b5_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e47 G with r5_11|b5_11
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 123352879030305 0 1 9 6 7 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 167333872035105 0 1 9 6 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e33 G with r3_9|b3_9
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 162136424742945 0 1 10 6 7 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 3318557992225 0 1 10 8 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 8068784472865 0 1 2 3 9 8 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 113252538794785 0 1 2 3 5 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 518237078305 0 1 2 3 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · rcases e8 G with r0_10|b0_10
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 167560753446945 0 1 5 7 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_0 G r0_11))
                    · exact Or.inr (fast10 57610957431040 2 3 11 10 8 9 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5))
                  · exact Or.inr (fast10 169685575697185 0 1 2 8 9 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e15 G with r1_7|b1_7
              · rcases e16 G with r1_8|b1_8
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 167414872434465 0 1 8 9 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 158765734297665 0 4 5 1 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 158837956952865 0 1 2 3 7 8 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_0 G r0_11))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e4 G with r0_6|b0_6
                          · rcases e41 G with r4_11|b4_11
                            · exact Or.inl (fast9 88478846287905 0 1 5 4 11 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 148732187246625 0 1 5 9 8 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                              · exact Or.inr (fast10 167568154968865 0 1 2 3 5 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                          · exact Or.inr (fast10 10411174150945 0 1 2 3 5 4 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_0 G b0_6))
                        · exact Or.inr (fast10 9241310348065 0 1 2 3 4 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 158837960343585 0 1 5 4 7 8 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 4412634798625 0 1 8 10 6 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 5524209244705 0 1 7 6 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
        · rcases e19 G with r1_11|b1_11
          · rcases e8 G with r0_10|b0_10
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 167488527532065 0 1 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e35 G with r3_11|b3_11
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 158675254935585 0 1 5 4 9 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_0 G r0_11))
                  · rcases e14 G with r1_6|b1_6
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 151003584294945 0 1 6 7 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 150977814492705 0 1 6 7 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 167402037864225 0 1 6 9 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 88551223222305 0 1 5 4 11 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 97858685793825 0 1 5 4 11 2 3 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_7 r7_10 (r10_0 G r0_10))
                                · rcases e15 G with r1_7|b1_7
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 150909668585505 0 1 5 9 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 186115549569280 2 3 5 9 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_2 G b2_11))
                                  · exact Or.inr (fast10 150676915447585 0 1 7 6 4 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 150922550341665 0 1 8 9 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 150909668585505 0 1 5 9 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169622875152640 2 3 5 9 8 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10))
                              · exact Or.inr (fast10 3317166479905 0 1 10 8 7 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 434924657185 0 1 6 7 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
                · rcases e16 G with r1_8|b1_8
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 10331664547905 0 4 5 1 8 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_0 G r0_10))
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 151046869500705 0 1 2 3 7 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                      · exact Or.inr (fast10 94590363910945 0 1 2 3 11 10 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                  · exact Or.inr (fast10 148448112712225 0 1 8 7 6 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) (b2_0 G b0_2))
            · rcases e10 G with r1_2|b1_2
              · rcases e58 G with r9_10|b9_10
                · exact Or.inl (fast9 167608246616865 0 1 2 3 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                · exact Or.inr (fast10 11649935553025 0 2 3 5 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 11036041560865 0 1 2 3 5 4 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 57197808097825 0 1 11 10 8 7 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
  · rcases e41 G with r4_11|b4_11
    · rcases e18 G with r1_10|b1_10
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 158536914458145 0 1 9 7 3 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_0 G r0_11))
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 161998658076705 0 1 10 7 9 8 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_0 G r0_11))
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 71023276027920 1 5 4 11 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_1 G r1_9))
            · rcases e15 G with r1_7|b1_7
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 70988916291600 1 5 4 11 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_1 G r1_9))
                · rcases e19 G with r1_11|b1_11
                  · rcases e8 G with r0_10|b0_10
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 76520867692560 1 5 4 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_1 G r1_9))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 88551323861025 0 1 5 4 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 97858148923425 0 1 5 4 11 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
                          · rcases e10 G with r1_2|b1_2
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 150634441949985 0 1 2 3 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 151076816831265 0 1 2 3 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 169841633992960 2 3 4 5 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 150921399435345 0 7 8 9 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 r7_8 (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 115657148792865 0 1 9 5 4 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 526542783265 0 1 2 3 4 5 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 582662570785 0 1 2 3 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 123515753214480 1 2 3 7 9 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5))
                        · exact Or.inr (fast10 169840291951105 0 2 3 5 4 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 11583649891105 0 1 2 3 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 57608514345505 0 1 11 10 8 9 6 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 370249595425 0 1 7 6 9 8 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
      · exact Or.inr (fast10 3659421686305 0 1 10 8 9 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
    · rcases e4 G with r0_6|b0_6
      · rcases e18 G with r1_10|b1_10
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 148435834524705 0 1 5 2 3 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
          · rcases e43 G with r5_7|b5_7
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 148779432149025 0 1 5 4 9 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 148796611756065 0 1 5 8 9 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                · rcases e15 G with r1_7|b1_7
                  · rcases e23 G with r2_7|b2_7
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 158555025987105 0 1 9 8 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 148641458552865 0 1 9 7 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e11 G with r1_3|b1_3
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 158773532439585 0 1 3 2 7 9 8 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_11 (r11_0 G r0_11))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 141181363172385 0 1 3 2 7 9 8 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 158546436052545 0 8 9 1 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_1 G r1_9) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 158331690964545 0 4 5 1 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 148435297658145 0 1 5 7 2 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                        · rcases e5 G with r0_7|b0_7
                                          · rcases e14 G with r1_6|b1_6
                                            · rcases e37 G with r4_7|b4_7
                                              · rcases e16 G with r1_8|b1_8
                                                · rcases e25 G with r2_9|b2_9
                                                  · exact Or.inl (fast9 150978418455585 0 1 3 2 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                  · rcases e33 G with r3_9|b3_9
                                                    · exact Or.inl (fast9 158619450496545 0 1 8 9 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                                    · rcases e52 G with r7_8|b7_8
                                                      · rcases e26 G with r2_10|b2_10
                                                        · exact Or.inl (fast9 148435566331425 0 1 5 4 7 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                        · rcases e12 G with r1_4|b1_4
                                                          · rcases e45 G with r5_9|b5_9
                                                            · exact Or.inl (fast9 150978422833185 0 1 4 5 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                            · rcases e10 G with r1_2|b1_2
                                                              · rcases e58 G with r9_10|b9_10
                                                                · exact Or.inl (fast9 167633915757345 0 1 2 3 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                                                · rcases e46 G with r5_10|b5_10
                                                                  · exact Or.inl (fast9 167127117349665 0 1 2 3 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                                                  · rcases e3 G with r0_5|b0_5
                                                                    · exact Or.inl (fast9 150634823177265 0 5 1 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_1 G r1_5) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                                                    · exact Or.inr (fast10 92865928180225 0 2 3 10 11 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                                              · exact Or.inr (fast10 167568154968865 0 1 2 3 5 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                                          · exact Or.inr (fast10 151075479050785 0 1 4 5 3 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                                      · exact Or.inr (fast10 111770235838720 2 3 5 4 10 11 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_2 G b2_9))
                                                · exact Or.inr (fast10 132229242460705 0 1 8 9 6 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                              · exact Or.inr (fast10 93022415368705 0 2 3 10 11 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 167168772961825 0 1 6 4 5 2 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 111633330614785 0 2 3 4 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e37 G with r4_7|b4_7
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 141181363172385 0 1 3 2 7 9 8 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 169840291951105 0 2 3 5 4 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 11585259385345 0 2 3 5 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 95140656198145 0 2 3 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 169342028768545 0 1 6 8 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e37 G with r4_7|b4_7
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 150840979510305 0 1 9 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 113902537226785 0 1 3 5 4 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 11583649887265 0 1 3 2 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 590143109665 0 1 3 5 4 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
                              · exact Or.inr (fast10 582662566945 0 1 3 2 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 57690101750305 0 1 11 10 4 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 95140659339520 2 3 5 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
                  · exact Or.inr (fast10 443262802465 0 1 7 6 4 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 76375669285120 2 3 4 11 10 8 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5))
        · exact Or.inr (fast10 3659421686305 0 1 10 8 9 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 113902704996865 0 2 3 5 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))

theorem b910_788 (b0_2 : G.blue 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r1_5 : G.red 1 5) (r3_7 : G.red 3 7) (_r1_9 : G.red 1 9) (b3_5 : G.blue 3 5) (r0_11 : G.red 0 11) (r7_9 : G.red 7 9) (r7_11 : G.red 7 11) (_b2_4 : G.blue 2 4) (r7_10 : G.red 7 10) (_b2_8 : G.blue 2 8) (b4_8 : G.blue 4 8) (b6_11 : G.blue 6 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · rcases e33 G with r3_9|b3_9
    · rcases e7 G with r0_9|b0_9
      · rcases e40 G with r4_10|b4_10
        · exact Or.inl (fast9 111671032184865 0 1 5 4 10 11 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_9 (r9_0 G r0_9))
        · rcases e14 G with r1_6|b1_6
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 167470488905505 0 1 6 7 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e27 G with r2_11|b2_11
              · exact Or.inl (fast9 111670273804065 0 1 6 7 10 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
              · rcases e39 G with r4_9|b4_9
                · exact Or.inl (fast9 167471247286305 0 1 5 4 9 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e43 G with r5_7|b5_7
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 95178357768225 0 1 5 4 11 10 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) r3_9 (r9_0 G r0_9))
                    · rcases e15 G with r1_7|b1_7
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 167539966758945 0 1 5 4 3 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 167539966497825 0 1 5 2 3 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 167415409301025 0 1 8 9 3 2 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 148806275703040 2 3 5 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                      · exact Or.inr (fast10 167569021798945 0 1 7 6 4 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                  · exact Or.inr (fast10 186334022344960 2 3 5 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
          · exact Or.inr (fast10 75892131338785 0 1 6 11 10 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 132667350004225 0 2 3 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
    · rcases e3 G with r0_5|b0_5
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 167561440460865 0 5 4 1 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
        · exact Or.inr (fast10 95137887918625 0 1 4 6 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 130038870127105 0 2 3 9 8 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
  · exact Or.inr (fast10 92371971185185 0 1 8 10 11 6 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) (b2_0 G b0_2))
end WildCycles.Offset
