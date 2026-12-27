import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_311 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (b5_11 : G.blue 5 11) (r0_9 : G.red 0 9) (r1_3 : G.red 1 3) (r2_9 : G.red 2 9) (b4_10 : G.blue 4 10) (r4_7 : G.red 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · exact Or.inl (fast9 76486397079585 0 1 3 11 10 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
  · rcases e51 G with r6_11|b6_11
    · exact Or.inl (fast9 70988922826785 0 1 3 11 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
    · rcases e50 G with r6_10|b6_10
      · exact Or.inl (fast9 57794783289600 2 3 11 10 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_2 G r2_9))
      · rcases e6 G with r0_8|b0_8
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 551172847905 0 1 3 6 7 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
          · rcases e20 G with r2_4|b2_4
            · rcases e3 G with r0_5|b0_5
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 70958504620065 0 1 3 11 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e17 G with r1_9|b1_9
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 70802545850145 0 1 3 11 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 654563423265 0 1 3 2 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 550889682465 0 1 6 7 4 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 76484784371745 0 1 3 11 10 5 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 76278629152545 0 1 3 11 10 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e8 G with r0_10|b0_10
                                · exact Or.inl (fast9 150839255987745 0 1 9 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 134794132652065 0 1 7 6 4 5 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_0 G b0_10))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 589760443425 0 1 3 2 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 146461227884800 2 3 9 8 10 4 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 345902625825 0 1 3 2 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 146460976218145 0 1 9 8 10 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 70957162444065 0 1 3 11 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                · exact Or.inr (fast10 131942278845985 0 1 7 6 3 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
            · rcases e3 G with r0_5|b0_5
              · rcases e16 G with r1_8|b1_8
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 435680719425 0 2 3 1 8 9 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                  · exact Or.inr (fast10 148804571111680 2 3 6 7 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
                · exact Or.inr (fast10 150676637631760 1 7 6 3 2 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
              · exact Or.inr (fast10 167126650803745 0 1 7 6 3 2 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
        · rcases e58 G with r9_10|b9_10
          · rcases e21 G with r2_5|b2_5
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 76278628038945 0 1 3 11 10 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
              · exact Or.inr (fast10 111712979648545 0 1 7 6 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 551172847905 0 1 3 6 7 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
              · exact Or.inr (fast10 9939434624545 0 1 7 6 3 2 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_0 G b0_8))
          · exact Or.inr (fast10 132603699331105 0 1 7 6 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))

theorem b910_312 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (b5_11 : G.blue 5 11) (r0_9 : G.red 0 9) (r1_3 : G.red 1 3) (r2_9 : G.red 2 9) (b4_10 : G.blue 4 10) (b4_7 : G.blue 4 7) (r6_9 : G.red 6 9) (b7_10 : G.blue 7 10) (r2_8 : G.red 2 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e46 G with r5_10|b5_10
  · exact Or.inl (fast9 76381704698145 0 1 3 11 10 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
  · rcases e41 G with r4_11|b4_11
    · exact Or.inl (fast9 70884146886945 0 1 3 11 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
    · rcases e50 G with r6_10|b6_10
      · exact Or.inl (fast9 76381799069985 0 1 3 11 10 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
      · rcases e3 G with r0_5|b0_5
        · rcases e55 G with r7_11|b7_11
          · exact Or.inl (fast9 70885583108385 0 1 3 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
          · rcases e22 G with r2_6|b2_6
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 74217161774625 0 1 10 11 3 2 6 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 r6_9 (r9_5 G r5_9) (r5_0 G r0_5))
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 581524534305 0 1 3 2 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e20 G with r2_4|b2_4
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 70738121340705 0 1 3 11 9 8 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) (r5_0 G r0_5))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e4 G with r0_6|b0_6
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 619641779745 0 1 3 7 6 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 76484786468385 0 1 3 11 10 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 134729708151040 2 3 7 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_2 G b2_10))
                        · exact Or.inr (fast10 113611456970785 0 1 7 8 9 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 149096373747745 0 1 7 6 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e1 G with r0_3|b0_3
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 580987663905 0 1 3 7 6 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 436097528865 0 1 3 2 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e2 G with r0_4|b0_4
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 76308834957345 0 1 3 11 10 9 8 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_6 (r6_0 G r0_6))
                                · rcases e16 G with r1_8|b1_8
                                  · exact Or.inl (fast9 296507045985 0 4 5 9 8 1 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8) r1_3 (r3_2 G) r2_6 (r6_0 G r0_6))
                                  · exact Or.inr (fast10 132603363800080 1 7 3 2 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 76308834957345 0 1 3 11 10 9 8 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) r2_6 (r6_0 G r0_6))
                                · rcases e32 G with r3_8|b3_8
                                  · rcases e16 G with r1_8|b1_8
                                    · rcases e42 G with r5_6|b5_6
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 652923336225 0 1 4 5 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e38 G with r4_8|b4_8
                                          · exact Or.inl (fast9 652925678625 0 1 3 2 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e51 G with r6_11|b6_11
                                            · exact Or.inl (fast9 123433208800545 0 1 8 9 2 3 11 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 144334114127905 0 1 10 9 8 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 73669264705825 0 1 10 11 5 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_0 G b0_4))
                                    · exact Or.inr (fast10 5787301349665 0 1 8 9 10 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_0 G b0_4))
                                  · exact Or.inr (fast10 148868676861985 0 1 7 3 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 150634073834785 0 1 7 3 2 4 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                      · exact Or.inr (fast10 111051554728225 0 1 7 6 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 169613099226640 1 7 8 9 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
            · rcases e33 G with r3_9|b3_9
              · rcases e1 G with r0_3|b0_3
                · rcases e28 G with r3_4|b3_4
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 436066071585 0 1 3 2 8 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 74247109105185 0 1 10 11 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 572968154145 0 1 3 2 8 7 6 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 414620858145 0 1 3 4 5 9 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 111338447204865 0 2 8 9 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e32 G with r3_8|b3_8
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 290066952705 0 2 8 9 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 130104131395840 2 3 7 8 9 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_2 G b2_6))
                                · exact Or.inr (fast10 146525400736000 2 3 8 9 10 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 289467298305 0 2 8 9 6 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 73669332535585 0 1 10 11 4 5 7 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_6 (b6_0 G b0_6))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e59 G with r9_11|b9_11
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 151131315839745 0 3 2 8 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 150976694810145 0 1 4 5 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 150930032981505 0 7 6 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e13 G with r1_5|b1_5
                              · exact Or.inl (fast9 150929448924705 0 1 5 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 167128572646945 0 1 5 4 3 2 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                      · exact Or.inr (fast10 146744440725760 2 3 4 5 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                    · exact Or.inr (fast10 169325671965985 0 1 7 6 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 113250642733345 0 1 7 4 5 11 10 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 146460976226560 2 3 9 8 10 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
        · rcases e20 G with r2_4|b2_4
          · rcases e16 G with r1_8|b1_8
            · rcases e59 G with r9_11|b9_11
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 620495189025 0 1 3 2 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 70885583108385 0 1 3 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 413482367265 0 1 3 7 6 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 76484786468385 0 1 3 11 10 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                      · rcases e17 G with r1_9|b1_9
                        · rcases e30 G with r3_6|b3_6
                          · rcases e14 G with r1_6|b1_6
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 141378562586145 0 1 6 7 8 2 3 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_0 G r0_9))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 588468602145 0 1 6 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e33 G with r3_9|b3_9
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 76278627055905 0 1 3 11 10 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 132603699331105 0 1 7 6 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 148804253335585 0 1 7 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 148435204920865 0 1 6 7 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 148434953262625 0 1 7 6 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 5723055027745 0 1 9 8 10 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 146742736125985 0 1 7 6 10 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 413482367265 0 1 3 7 6 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e33 G with r3_9|b3_9
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 76484786468385 0 1 3 11 10 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 4412955780385 0 1 8 10 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 148804253335585 0 1 7 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
          · rcases e33 G with r3_9|b3_9
            · rcases e30 G with r3_6|b3_6
              · rcases e16 G with r1_8|b1_8
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 70885583108385 0 1 3 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 70885834766625 0 1 3 11 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e39 G with r4_9|b4_9
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 516843125025 0 1 3 5 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 564621038625 0 1 8 2 3 6 7 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_0 G r0_4))
                              · rcases e17 G with r1_9|b1_9
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e18 G with r1_10|b1_10
                                    · exact Or.inl (fast9 74217041647905 0 1 10 11 3 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                    · rcases e34 G with r3_10|b3_10
                                      · rcases e31 G with r3_7|b3_7
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 517094783265 0 1 3 5 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 551739939105 0 1 4 5 3 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 414334662945 0 1 3 5 4 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                              · rcases e1 G with r0_3|b0_3
                                                · rcases e28 G with r3_4|b3_4
                                                  · rcases e58 G with r9_10|b9_10
                                                    · rcases e13 G with r1_5|b1_5
                                                      · exact Or.inl (fast9 517093738785 0 1 5 3 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                                      · rcases e14 G with r1_6|b1_6
                                                        · exact Or.inl (fast9 515453045025 0 1 6 3 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                                        · rcases e57 G with r8_11|b8_11
                                                          · exact Or.inl (fast9 70725234231585 0 1 8 11 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                                          · rcases e32 G with r3_8|b3_8
                                                            · rcases e19 G with r1_11|b1_11
                                                              · exact Or.inl (fast9 53291960846625 0 1 11 3 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                                              · rcases e52 G with r7_8|b7_8
                                                                · exact Or.inl (fast9 632526692385 0 1 8 7 6 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                                                · exact Or.inr (fast10 73690493028385 0 1 10 11 8 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) (b5_0 G b0_5))
                                                            · exact Or.inr (fast10 148459900982305 0 1 6 2 3 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                    · rcases e32 G with r3_8|b3_8
                                                      · rcases e48 G with r6_8|b6_8
                                                        · exact Or.inl (fast9 632778350625 0 1 8 6 7 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                                        · exact Or.inr (fast10 167633741873185 0 1 4 7 6 8 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                      · exact Or.inr (fast10 167632584266785 0 1 4 2 3 8 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 167127757833505 0 1 4 3 2 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 129743852906785 0 1 4 5 7 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 73668984666145 0 1 10 11 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 167126650680865 0 1 7 6 4 2 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 146742736125985 0 1 7 6 10 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 146460375580705 0 1 9 8 10 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 167569032282145 0 1 7 6 4 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                        · exact Or.inr (fast10 111051557804065 0 1 7 6 10 11 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_5 (b5_0 G b0_5))
                    · rcases e32 G with r3_8|b3_8
                      · rcases e14 G with r1_6|b1_6
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 516811667745 0 1 3 6 7 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 57690101405985 0 1 11 10 3 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_6 r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                              · exact Or.inr (fast10 167126650680865 0 1 7 6 4 2 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                            · exact Or.inr (fast10 57610420682785 0 1 11 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 148804572086305 0 1 6 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 5524211464225 0 1 7 6 10 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                · rcases e53 G with r7_9|b7_9
                  · rcases e59 G with r9_11|b9_11
                    · rcases e22 G with r2_6|b2_6
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 74288019297825 0 1 10 11 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 151115823854625 0 1 3 2 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 345615067425 0 1 4 5 9 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 76280632457505 0 1 3 11 10 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 106069669984545 0 1 3 7 6 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 146524548431905 0 1 8 9 10 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 4412637018145 0 1 8 10 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e34 G with r3_10|b3_10
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 106069921642785 0 1 3 6 7 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                            · exact Or.inr (fast10 92373600765985 0 1 8 10 11 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 148434953266465 0 1 7 6 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 167126650807585 0 1 7 6 2 3 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                    · exact Or.inr (fast10 146742736125985 0 1 7 6 10 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 167414984015905 0 1 8 9 7 6 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
              · exact Or.inr (fast10 167126650803745 0 1 7 6 3 2 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
            · exact Or.inr (fast10 4832654620705 0 1 7 10 8 9 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))

theorem b910_313 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (b5_11 : G.blue 5 11) (r0_9 : G.red 0 9) (r1_3 : G.red 1 3) (r2_9 : G.red 2 9) (b4_10 : G.blue 4 10) (b4_7 : G.blue 4 7) (r6_9 : G.red 6 9) (b7_10 : G.blue 7 10) (b2_8 : G.blue 2 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · rcases e30 G with r3_6|b3_6
    · rcases e46 G with r5_10|b5_10
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 76486797176865 0 1 3 11 10 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
        · rcases e55 G with r7_11|b7_11
          · exact Or.inl (fast9 113869590638625 0 1 3 6 7 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_0 G r0_9))
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 111669154117665 0 1 4 5 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
            · rcases e1 G with r0_3|b0_3
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 76519144108065 0 1 3 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e4 G with r0_6|b0_6
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 76416064895265 0 1 3 11 10 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 76484784371745 0 1 3 11 10 5 4 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_0 G r0_9))
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 167469472822305 0 1 3 2 9 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 167539249262625 0 1 3 7 6 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 113912000815360 2 3 7 6 5 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_2 G b2_8))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 95147256725505 0 6 7 3 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 185853171427105 0 1 4 5 7 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e10 G with r1_2|b1_2
                      · exact Or.inl (fast9 95146417865505 0 1 2 3 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · exact Or.inr (fast10 131961165513505 0 1 2 8 4 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 148462423459105 0 1 4 3 2 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 113285404010785 0 1 4 5 7 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
      · rcases e1 G with r0_3|b0_3
        · rcases e41 G with r4_11|b4_11
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 74148322056225 0 1 10 11 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 70989239365665 0 1 3 11 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 111669225664545 0 1 3 6 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e29 G with r3_5|b3_5
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 106173609357345 0 1 3 5 4 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150976697152545 0 1 3 2 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 88549348492065 0 1 2 3 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 113799458011425 0 1 3 5 4 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                          · exact Or.inr (fast10 111341280428560 1 2 8 9 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 70852337283105 0 1 3 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                    · exact Or.inr (fast10 3318557992225 0 1 10 8 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e10 G with r1_2|b1_2
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 590112375585 0 1 2 3 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 88551068812065 0 1 2 3 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e28 G with r3_4|b3_4
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 619641791265 0 1 2 7 6 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 453242007585 0 1 3 4 5 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150907976577825 0 1 2 9 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e17 G with r1_9|b1_9
                          · rcases e14 G with r1_6|b1_6
                            · rcases e59 G with r9_11|b9_11
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 130330866500385 0 1 2 3 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 92977460896545 0 1 2 10 11 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 579877554465 0 1 6 3 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · rcases e33 G with r3_9|b3_9
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 550887643425 0 1 6 7 3 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 169351373669665 0 1 7 3 2 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 11438312215585 0 1 7 2 3 9 8 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 134729708142625 0 1 7 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 588532507425 0 1 2 5 4 3 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 169347397453345 0 1 6 7 8 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169549748438305 0 1 9 8 2 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e9 G with r0_11|b0_11
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 158627755229985 0 1 2 9 8 7 6 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) r3_11 (r11_0 G r0_11))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 132561028277025 0 1 2 7 6 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 95039045321505 0 1 2 3 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                            · rcases e17 G with r1_9|b1_9
                              · rcases e14 G with r1_6|b1_6
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 113838175310625 0 1 2 6 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 148460722062625 0 1 7 6 2 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 148460973720865 0 1 6 7 2 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 148659028755745 0 1 9 8 2 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 185852634687265 0 1 7 5 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 132604236079360 2 3 4 6 7 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
            · rcases e58 G with r9_10|b9_10
              · rcases e5 G with r0_7|b0_7
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 346151941665 0 1 4 5 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 113800862775585 0 1 3 6 7 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e3 G with r0_5|b0_5
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 483593106465 0 1 3 2 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 500772974625 0 1 3 8 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 130088519611425 0 1 3 2 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · rcases e33 G with r3_9|b3_9
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 111328104771585 0 5 4 9 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
                                  · exact Or.inr (fast10 148724674527760 1 2 8 9 4 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                                · exact Or.inr (fast10 167424812266000 1 2 3 9 8 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_1 G b1_7))
                        · exact Or.inr (fast10 111069878616865 0 1 2 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 111070697501200 1 2 3 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                · exact Or.inr (fast10 111070697489185 0 1 2 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 111341280428560 1 2 8 9 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
        · exact Or.inr (fast10 113284868253985 0 1 7 4 5 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
    · rcases e2 G with r0_4|b0_4
      · rcases e58 G with r9_10|b9_10
        · rcases e3 G with r0_5|b0_5
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 345586086945 0 1 3 2 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
            · rcases e39 G with r4_9|b4_9
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 70851233329185 0 1 3 11 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 130085973887265 0 1 4 5 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 75894910781200 1 4 5 11 10 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7))
              · exact Or.inr (fast10 113912252473600 2 3 6 7 5 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_2 G b2_8))
          · exact Or.inr (fast10 8827041306145 0 1 7 6 3 2 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 132603950997760 2 3 6 7 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
      · rcases e19 G with r1_11|b1_11
        · rcases e58 G with r9_10|b9_10
          · rcases e3 G with r0_5|b0_5
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 76278629152545 0 1 3 11 10 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
              · rcases e53 G with r7_9|b7_9
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 76418037856545 0 1 3 11 10 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 76280632457505 0 1 3 11 10 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · exact Or.inr (fast10 148460722062625 0 1 7 6 2 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 113913325953280 2 3 6 4 5 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_2 G b2_8))
            · exact Or.inr (fast10 8827041306145 0 1 7 6 3 2 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 10476298327585 0 1 7 6 3 2 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_0 G b0_4))
        · exact Or.inr (fast10 57198630303265 0 1 11 10 8 2 3 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
  · rcases e28 G with r3_4|b3_4
    · rcases e26 G with r2_10|b2_10
      · rcases e59 G with r9_11|b9_11
        · exact Or.inl (fast9 132353717713185 0 1 3 4 5 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
        · rcases e13 G with r1_5|b1_5
          · exact Or.inl (fast9 113868176381985 0 1 5 4 3 11 10 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_0 G r0_9))
          · exact Or.inr (fast10 149097192620065 0 1 5 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 131985224042785 0 1 7 6 4 5 11 10 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_0 G b0_8))
    · exact Or.inr (fast10 92402738497825 0 1 7 10 11 5 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_0 G b0_8))

theorem b910_314 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (b5_11 : G.blue 5 11) (_r0_9 : G.red 0 9) (r1_3 : G.red 1 3) (r2_9 : G.red 2 9) (b4_10 : G.blue 4 10) (b4_7 : G.blue 4 7) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e4 G with r0_6|b0_6
    · rcases e24 G with r2_8|b2_8
      · rcases e46 G with r5_10|b5_10
        · exact Or.inl (fast9 76381704698145 0 1 3 11 10 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
        · rcases e9 G with r0_11|b0_11
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 436097528865 0 1 3 2 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 74148324398625 0 1 10 11 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 70875559310625 0 1 3 11 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 298654529025 0 4 5 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                  · exact Or.inr (fast10 186333771669760 2 3 7 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
          · exact Or.inr (fast10 183988691402785 0 1 7 6 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_0 G b0_11))
      · rcases e34 G with r3_10|b3_10
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 92865791864865 0 1 3 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
          · rcases e8 G with r0_10|b0_10
            · rcases e29 G with r3_5|b3_5
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 444683404545 0 4 5 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57655649981985 0 1 11 10 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e28 G with r3_4|b3_4
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 150920895033345 0 6 8 9 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 129744673985025 0 2 5 4 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 113251999568385 0 2 5 4 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 150847847035905 0 8 9 2 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 93021347971105 0 1 7 10 11 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 186114412906000 1 7 6 9 8 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 176218810381840 1 7 6 9 8 2 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_1 G b1_11))
                    · exact Or.inr (fast10 113284868253985 0 1 7 4 5 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 76529744093440 2 3 5 11 10 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
            · exact Or.inr (fast10 134510667169825 0 1 7 6 9 8 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 74330722935040 2 3 10 11 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
    · exact Or.inr (fast10 113903511273505 0 1 7 4 5 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
  · exact Or.inr (fast10 148804319445025 0 1 7 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))

theorem b910_315 (_r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (b5_11 : G.blue 5 11) (r0_9 : G.red 0 9) (r1_3 : G.red 1 3) (b2_9 : G.blue 2 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e31 G with r3_7|b3_7
  · rcases e10 G with r1_2|b1_2
    · rcases e40 G with r4_10|b4_10
      · exact Or.inl (fast9 95176484143905 0 1 2 3 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
      · rcases e6 G with r0_8|b0_8
        · rcases e42 G with r5_6|b5_6
          · exact Or.inl (fast9 589860717345 0 1 2 3 7 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e28 G with r3_4|b3_4
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 619893449505 0 1 2 6 7 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
              · rcases e9 G with r0_11|b0_11
                · rcases e3 G with r0_5|b0_5
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 581272879905 0 1 2 3 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 74255697334305 0 1 10 11 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 158845077111585 0 1 2 3 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 167606810395425 0 1 2 3 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e1 G with r0_3|b0_3
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 590138856225 0 1 2 4 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150847845922305 0 8 9 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 134794132652065 0 1 7 6 4 5 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 7177763137825 0 1 7 6 4 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 169840778479120 1 7 6 5 4 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 9239358145825 0 1 7 6 2 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · rcases e38 G with r4_8|b4_8
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 94596662575905 0 1 2 3 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_0 G r0_8))
                    · rcases e12 G with r1_4|b1_4
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 452137070625 0 1 3 7 6 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                        · exact Or.inr (fast10 183988691402785 0 1 7 6 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 186332949448225 0 1 4 5 6 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 176365124453665 0 1 7 6 2 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_0 G b0_11))
            · rcases e8 G with r0_10|b0_10
              · rcases e19 G with r1_11|b1_11
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 589760447265 0 1 2 3 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (fast10 132668408930560 2 3 4 7 6 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_7 (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                · exact Or.inr (fast10 186333448656400 1 7 6 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 11584399566625 0 1 7 6 4 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
        · rcases e28 G with r3_4|b3_4
          · rcases e27 G with r2_11|b2_11
            · rcases e34 G with r3_10|b3_10
              · exact Or.inl (fast9 76484786479905 0 1 2 11 10 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 7259367503905 0 1 7 6 4 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 123807606310945 0 1 7 6 4 5 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_2 G b2_11) b2_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e50 G with r6_10|b6_10
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 76486765719585 0 1 3 11 10 6 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 132668660588800 2 3 4 6 7 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
            · exact Or.inr (fast10 6159855941665 0 1 7 6 10 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
    · exact Or.inr (fast10 111276855919120 1 2 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
  · exact Or.inr (fast10 132668123848960 2 3 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))

theorem b910_316 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (b5_11 : G.blue 5 11) (r0_9 : G.red 0 9) (b1_3 : G.blue 1 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e24 G with r2_8|b2_8
  · rcases e49 G with r6_9|b6_9
    · rcases e8 G with r0_10|b0_10
      · rcases e33 G with r3_9|b3_9
        · rcases e37 G with r4_7|b4_7
          · rcases e13 G with r1_5|b1_5
            · exact Or.inl (fast9 482482620705 0 1 5 4 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 482167064865 0 1 6 7 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 76486397080065 0 2 3 11 10 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e25 G with r2_9|b2_9
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 150976694810145 0 1 4 5 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 150929449055745 0 4 5 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 10172185915905 0 2 3 9 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 150771978209025 0 9 5 4 7 6 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) r2_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 151068008804865 0 2 6 7 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 94590363907105 0 1 3 2 11 10 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                        · exact Or.inr (fast10 148435774354465 0 1 3 2 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 6895446860560 1 3 2 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
          · rcases e5 G with r0_7|b0_7
            · exact Or.inl (fast9 150930032981505 0 7 6 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e17 G with r1_9|b1_9
              · rcases e32 G with r3_8|b3_8
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 129948535064865 0 1 9 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 150839258203425 0 1 9 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 150658867229985 0 1 4 5 2 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 129949939829025 0 1 9 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 150841231164705 0 1 9 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 151066888008705 0 4 5 2 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 150866430554145 0 1 9 6 7 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 150839255987745 0 1 9 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 131982741025825 0 1 3 2 4 5 11 10 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_0 G b0_7))
                              · exact Or.inr (fast10 150635868992545 0 1 3 2 6 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_0 G b0_7))
                          · exact Or.inr (fast10 8068784469025 0 1 3 2 9 8 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 113252538790945 0 1 3 2 5 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 111070697500705 0 1 3 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 111276855918625 0 1 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 111276855926800 1 3 9 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
      · rcases e23 G with r2_7|b2_7
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 57658197745920 2 3 11 10 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
          · rcases e20 G with r2_4|b2_4
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 74285763221025 0 1 10 11 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
              · rcases e52 G with r7_8|b7_8
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 57627846385920 2 3 11 10 5 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_2 G r2_8))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 141378562586145 0 1 6 7 8 2 3 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_0 G r0_9))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 76521117069825 0 2 3 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 345581525025 0 1 4 5 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                            · rcases e13 G with r1_5|b1_5
                              · exact Or.inl (fast9 646261769505 0 1 5 4 2 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 453242004225 0 3 2 4 5 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 371384881665 0 2 4 5 9 8 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e58 G with r9_10|b9_10
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 148868985557505 0 2 6 7 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 150676134310945 0 1 3 2 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 132602894037025 0 1 3 6 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 6159088187425 0 1 4 5 10 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                          · rcases e25 G with r2_9|b2_9
                            · rcases e32 G with r3_8|b3_8
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 111545678373120 2 3 8 7 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                                · rcases e19 G with r1_11|b1_11
                                  · exact Or.inl (fast9 53422816511265 0 1 11 3 2 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 151128178172160 2 3 8 7 6 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) r5_9 r9_11 (r11_10 G) (r10_2 G r2_10))
                                      · rcases e33 G with r3_9|b3_9
                                        · rcases e21 G with r2_5|b2_5
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 646258578465 0 1 4 2 3 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                                            · rcases e13 G with r1_5|b1_5
                                              · exact Or.inl (fast9 646261527585 0 1 5 2 3 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_0 G r0_9))
                                              · rcases e37 G with r4_7|b4_7
                                                · exact Or.inl (fast9 151128094613760 2 3 8 7 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_4 G r4_7) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_2 G r2_10))
                                                · rcases e27 G with r2_11|b2_11
                                                  · rcases e22 G with r2_6|b2_6
                                                    · rcases e41 G with r4_11|b4_11
                                                      · exact Or.inl (fast9 158756041662720 2 3 8 7 6 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_2 G r2_11))
                                                      · rcases e10 G with r1_2|b1_2
                                                        · rcases e2 G with r0_4|b0_4
                                                          · exact Or.inl (fast9 508224406305 0 1 2 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                                          · rcases e17 G with r1_9|b1_9
                                                            · rcases e4 G with r0_6|b0_6
                                                              · exact Or.inl (fast9 88405610349345 0 1 2 3 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                                              · rcases e53 G with r7_9|b7_9
                                                                · rcases e39 G with r4_9|b4_9
                                                                  · rcases e3 G with r0_5|b0_5
                                                                    · exact Or.inl (fast9 572968157985 0 1 2 3 8 7 6 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                                                    · rcases e51 G with r6_11|b6_11
                                                                      · exact Or.inl (fast9 141379166552865 0 1 2 3 8 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                                                      · rcases e58 G with r9_10|b9_10
                                                                        · rcases e43 G with r5_7|b5_7
                                                                          · exact Or.inl (fast9 641568621345 0 1 2 3 8 7 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_0 G r0_9))
                                                                          · rcases e30 G with r3_6|b3_6
                                                                            · exact Or.inl (fast9 132561028277025 0 1 2 7 6 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                                                            · rcases e16 G with r1_8|b1_8
                                                                              · exact Or.inl (fast9 132573829293345 0 1 8 7 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                                                              · exact Or.inr (fast10 92374167887905 0 1 8 10 11 4 5 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                                                                        · rcases e6 G with r0_8|b0_8
                                                                          · exact Or.inl (fast9 88414166729505 0 1 2 3 11 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                                                                          · exact Or.inr (fast10 97420432310305 0 1 4 5 11 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                                                  · exact Or.inr (fast10 76375695818785 0 1 5 11 10 8 9 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) (b6_0 G b0_6))
                                                                · exact Or.inr (fast10 95140408655905 0 1 4 5 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                                            · exact Or.inr (fast10 111276570837025 0 1 9 8 10 11 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                                        · exact Or.inr (fast10 169326494032705 0 3 2 1 6 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                                    · exact Or.inr (fast10 169326494037025 0 1 3 2 6 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 98958603400225 0 1 3 2 11 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 129743253252385 0 1 7 6 4 10 11 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 113902588567585 0 1 6 4 5 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 131942274410785 0 1 7 6 4 5 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 131980929114145 0 1 7 6 4 5 11 10 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_0 G b0_3))
                            · exact Or.inr (fast10 7176946231585 0 1 6 4 5 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 134729708142625 0 1 7 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                · rcases e32 G with r3_8|b3_8
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 53210357713185 0 1 11 3 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e29 G with r3_5|b3_5
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 95041589756160 2 4 5 3 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
                        · exact Or.inr (fast10 64426493673505 0 1 11 5 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e58 G with r9_10|b9_10
                          · rcases e10 G with r1_2|b1_2
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 158772061569825 0 1 2 4 5 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 185853809078305 0 1 3 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 11036041560865 0 1 2 3 5 4 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 11649935552545 0 1 3 5 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 11366497334305 0 1 3 2 9 8 7 6 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 169343422246945 0 1 3 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e43 G with r5_7|b5_7
              · rcases e48 G with r6_8|b6_8
                · rcases e33 G with r3_9|b3_9
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74287641810465 0 1 10 11 3 2 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 141357310244385 0 1 4 5 7 2 3 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_0 G r0_9))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 70989239366145 0 2 3 11 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 76486797177345 0 2 3 11 10 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 298341446145 0 2 3 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                · rcases e13 G with r1_5|b1_5
                                  · exact Or.inl (fast9 654029382945 0 1 5 7 2 3 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 53431121233185 0 1 11 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 76520865411585 0 2 3 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e17 G with r1_9|b1_9
                                          · exact Or.inl (fast9 237670275105 0 1 9 5 7 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                          · rcases e3 G with r0_5|b0_5
                                            · exact Or.inl (fast9 70740385739265 0 2 3 11 9 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 167127757960225 0 1 3 2 4 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 76486765720065 0 2 3 11 10 6 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 111051554728225 0 1 7 6 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 169325671962145 0 1 7 6 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 134728835740705 0 1 3 2 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 11584399570465 0 1 7 6 4 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 113286898262800 1 3 2 4 5 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
              · exact Or.inr (fast10 169326779118625 0 1 3 2 4 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 169326242378785 0 1 3 2 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e28 G with r3_4|b3_4
      · rcases e8 G with r0_10|b0_10
        · exact Or.inl (fast9 150920861479425 0 2 8 9 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e52 G with r7_8|b7_8
          · rcases e23 G with r2_7|b2_7
            · rcases e21 G with r2_5|b2_5
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 76521117069825 0 2 3 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e2 G with r0_4|b0_4
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 619608237345 0 1 6 7 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 53283373270305 0 1 11 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 74321993160225 0 1 10 11 3 2 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 70988922827265 0 2 3 11 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 76486397080065 0 2 3 11 10 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 508224418305 0 2 3 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 76310832034305 0 2 3 11 10 9 8 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_4 G r4_7) (r4_0 G r0_4))
                                    · rcases e20 G with r2_4|b2_4
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 434873340705 0 1 2 7 8 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                        · rcases e38 G with r4_8|b4_8
                                          · rcases e33 G with r3_9|b3_9
                                            · rcases e13 G with r1_5|b1_5
                                              · exact Or.inl (fast9 654717637665 0 1 5 2 3 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e4 G with r0_6|b0_6
                                                · exact Or.inl (fast9 444685627905 0 2 3 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                                · rcases e42 G with r5_6|b5_6
                                                  · exact Or.inl (fast9 654820258305 0 2 3 4 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                                                  · rcases e25 G with r2_9|b2_9
                                                    · rcases e32 G with r3_8|b3_8
                                                      · rcases e46 G with r5_10|b5_10
                                                        · exact Or.inl (fast9 76519144108545 0 2 3 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                                        · rcases e16 G with r1_8|b1_8
                                                          · exact Or.inl (fast9 632979670305 0 1 8 3 2 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                                                          · exact Or.inr (fast10 132602894037520 1 2 3 6 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                                                      · exact Or.inr (fast10 169758708220705 0 1 2 3 8 9 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_0 G b0_10))
                                                    · exact Or.inr (fast10 130038901572385 0 1 2 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                                            · exact Or.inr (fast10 169668497589025 0 1 2 3 9 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 169694233833505 0 1 3 6 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                      · exact Or.inr (fast10 134142975357985 0 1 3 2 4 5 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_0 G b0_10))
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 150921398350080 2 7 8 9 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10))
                                  · exact Or.inr (fast10 131942274410785 0 1 7 6 4 5 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 64361817505825 0 1 11 5 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 148804319445025 0 1 7 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 11583649887265 0 1 3 2 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 169326242378785 0 1 3 2 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169686482747425 0 1 7 8 9 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 95140660322320 1 3 4 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
  · exact Or.inr (fast10 111070697497360 1 3 2 8 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))

theorem b910_317 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (r1_8 : G.red 1 8) (r2_4 : G.red 2 4) (r3_5 : G.red 3 5) (r0_9 : G.red 0 9) (r0_10 : G.red 0 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · exact Or.inl (fast9 151002464399985 0 2 3 5 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_0 G r0_10))
  · rcases e27 G with r2_11|b2_11
    · exact Or.inl (fast9 150920861083425 0 1 8 9 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
    · rcases e53 G with r7_9|b7_9
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 150978422649345 0 2 3 5 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e30 G with r3_6|b3_6
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 150771404854785 0 9 7 6 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 358214568225 0 1 8 5 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
              · rcases e10 G with r1_2|b1_2
                · exact Or.inl (fast9 620745745185 0 1 2 4 5 3 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                · exact Or.inr (fast10 75894915346960 1 2 3 11 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
          · rcases e39 G with r4_9|b4_9
            · rcases e44 G with r5_8|b5_8
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 151060178337825 0 1 8 5 4 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 10322824200225 0 1 8 5 4 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 150645982582305 0 1 8 5 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e14 G with r1_6|b1_6
                        · exact Or.inl (fast9 344729348385 0 1 6 7 9 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 151075479171585 0 2 3 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 633629333025 0 1 8 5 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 426611546145 0 1 8 6 7 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                · rcases e13 G with r1_5|b1_5
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 151114132899105 0 1 5 3 2 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 10183376328225 0 1 8 9 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 362391509025 0 1 5 8 9 7 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 184272407568640 2 3 6 7 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11))
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 565061187105 0 1 8 5 4 2 3 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 10320810968865 0 1 8 5 4 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                                        · exact Or.inr (fast10 167128539100705 0 1 5 4 6 2 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 186332930594320 1 5 4 6 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 10183376328225 0 1 8 9 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 148434948827425 0 1 7 6 4 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 10183376205345 0 1 8 9 4 2 3 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_5 r5_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 181645313777920 2 3 9 8 10 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_2 G b2_11))
              · rcases e1 G with r0_3|b0_3
                · rcases e10 G with r1_2|b1_2
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 151047294173985 0 1 2 3 5 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 10309940036385 0 1 2 3 5 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 151075479896865 0 1 2 3 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 344729225505 0 1 6 7 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e42 G with r5_6|b5_6
                                · exact Or.inl (fast9 551741375265 0 1 2 3 5 6 7 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_0 G r0_4))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 413735031585 0 1 2 6 7 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 10475429769825 0 2 3 5 4 1 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 582241038945 0 2 3 5 4 1 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 167635313754145 0 1 6 4 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                              · exact Or.inr (fast10 111070692935440 1 4 5 8 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7))
                        · exact Or.inr (fast10 113284939927585 0 1 7 6 3 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 75894915346960 1 2 3 11 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                · exact Or.inr (fast10 167156711268385 0 1 7 6 4 5 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
            · rcases e43 G with r5_7|b5_7
              · rcases e1 G with r0_3|b0_3
                · exact Or.inl (fast9 289111775265 0 1 8 9 7 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                · exact Or.inr (fast10 167569021837345 0 1 7 6 4 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
              · exact Or.inr (fast10 186333990887680 2 3 6 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
      · rcases e28 G with r3_4|b3_4
        · rcases e47 G with r5_11|b5_11
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 151066892055105 0 2 3 1 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 150920863506465 0 1 8 9 4 3 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) r3_5 r5_11 (r11_10 G) (r10_0 G r0_10))
              · exact Or.inr (fast10 76375944340240 1 3 2 11 10 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_1 G b1_7))
          · rcases e4 G with r0_6|b0_6
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 10183373125665 0 1 8 9 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_0 G r0_10))
              · exact Or.inr (fast10 64362069172480 2 3 11 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_2 G b2_10))
            · exact Or.inr (fast10 130039706877985 0 1 7 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
        · rcases e42 G with r5_6|b5_6
          · rcases e10 G with r1_2|b1_2
            · rcases e1 G with r0_3|b0_3
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 654820000545 0 1 2 3 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 151075479896865 0 1 2 3 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 150635077976865 0 1 2 3 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 290320311585 0 1 8 9 2 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 287853484065 0 1 8 9 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 10191966249825 0 3 2 9 8 1 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8) r1_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 57765822595105 0 1 11 10 5 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                            · exact Or.inr (fast10 106135772415265 0 1 4 3 2 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 186333448656400 1 7 6 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 57610410237985 0 1 11 10 8 9 7 6 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_0 G b0_3))
            · exact Or.inr (fast10 186334555943440 1 2 3 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
          · exact Or.inr (fast10 186334560067840 2 3 4 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))

theorem b910_318 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (r1_8 : G.red 1 8) (r2_4 : G.red 2 4) (r3_5 : G.red 3 5) (r0_9 : G.red 0 9) (b0_10 : G.blue 0 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e52 G with r7_8|b7_8
    · exact Or.inl (fast9 632526239265 0 1 8 7 6 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
    · rcases e47 G with r5_11|b5_11
      · rcases e18 G with r1_10|b1_10
        · exact Or.inl (fast9 95210839224945 0 2 3 5 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_1 G r1_10) r1_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 111338444589345 0 1 8 9 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e44 G with r5_8|b5_8
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 633629333025 0 1 8 5 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
              · rcases e10 G with r1_2|b1_2
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 130362265043745 0 1 2 6 7 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 654252049185 0 1 2 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 111703583884065 0 1 2 6 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 r6_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 106207367922465 0 1 2 6 7 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e21 G with r2_5|b2_5
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 654251680545 0 1 2 6 7 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 111703517037345 0 1 2 4 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 369442198305 0 1 2 6 9 8 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                    · rcases e24 G with r2_8|b2_8
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 111703516791585 0 1 2 3 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e26 G with r2_10|b2_10
                                          · exact Or.inl (fast9 111063567209505 0 1 8 2 10 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                          · rcases e9 G with r0_11|b0_11
                                            · exact Or.inl (fast9 158480007128385 0 9 8 1 2 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_1 G r1_8) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                                            · exact Or.inr (fast10 183988681480225 0 1 7 6 9 8 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                                      · exact Or.inr (fast10 169695030314785 0 1 7 6 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e25 G with r2_9|b2_9
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 111703516791585 0 1 2 3 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 289750947105 0 1 8 9 2 6 7 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_0 G r0_3))
                                          · rcases e24 G with r2_8|b2_8
                                            · rcases e26 G with r2_10|b2_10
                                              · exact Or.inl (fast9 130030143313185 0 1 8 9 2 10 11 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_0 G r0_3))
                                              · rcases e6 G with r0_8|b0_8
                                                · rcases e5 G with r0_7|b0_7
                                                  · exact Or.inl (fast9 290318214945 0 1 8 9 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                  · rcases e17 G with r1_9|b1_9
                                                    · rcases e9 G with r0_11|b0_11
                                                      · rcases e46 G with r5_10|b5_10
                                                        · exact Or.inl (fast9 167413537596705 0 1 8 9 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_0 G r0_11))
                                                        · rcases e51 G with r6_11|b6_11
                                                          · exact Or.inl (fast9 158617576695585 0 1 8 9 5 3 2 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 r6_11 (r11_0 G r0_11))
                                                          · rcases e19 G with r1_11|b1_11
                                                            · exact Or.inl (fast9 158836486054785 0 3 2 4 5 8 9 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_0 G r0_11))
                                                            · exact Or.inr (fast10 59376471131425 0 1 11 3 2 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                                      · rcases e14 G with r1_6|b1_6
                                                        · rcases e48 G with r6_8|b6_8
                                                          · exact Or.inl (fast9 360836470305 0 1 6 8 9 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                                          · exact Or.inr (fast10 186398196170785 0 1 7 5 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                                        · exact Or.inr (fast10 185819131574305 0 1 6 4 5 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 11219803539745 0 1 9 8 7 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_0 G b0_10))
                                                · exact Or.inr (fast10 9458327840545 0 1 7 5 4 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 11648761161505 0 1 7 5 4 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                      · exact Or.inr (fast10 11584399566625 0 1 7 6 4 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 130103965745185 0 1 7 8 9 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 169325669746465 0 1 7 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e12 G with r1_4|b1_4
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 111703516791585 0 1 2 3 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 654252049185 0 1 2 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e38 G with r4_8|b4_8
                              · rcases e5 G with r0_7|b0_7
                                · exact Or.inl (fast9 19735471905 0 1 4 8 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 111703517037345 0 1 2 4 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e13 G with r1_5|b1_5
                                    · rcases e31 G with r3_7|b3_7
                                      · exact Or.inl (fast9 654251680545 0 1 2 6 7 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e46 G with r5_10|b5_10
                                        · rcases e55 G with r7_11|b7_11
                                          · exact Or.inl (fast9 106207367922465 0 1 2 6 7 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e27 G with r2_11|b2_11
                                            · exact Or.inl (fast9 76519144096545 0 1 2 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 631499941665 0 1 8 4 5 3 2 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 r6_9 (r9_0 G r0_9))
                                              · exact Or.inr (fast10 148804309395745 0 1 7 6 9 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                        · rcases e24 G with r2_8|b2_8
                                          · rcases e25 G with r2_9|b2_9
                                            · rcases e26 G with r2_10|b2_10
                                              · exact Or.inl (fast9 93011818513185 0 1 2 10 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                              · rcases e33 G with r3_9|b3_9
                                                · rcases e43 G with r5_7|b5_7
                                                  · exact Or.inl (fast9 654251066145 0 1 2 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                                  · rcases e57 G with r8_11|b8_11
                                                    · exact Or.inl (fast9 123798143849505 0 1 4 2 3 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                                    · exact Or.inr (fast10 64134189687040 2 3 11 8 9 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10))
                                                · exact Or.inr (fast10 8350295498785 0 1 7 6 4 5 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 7177701206305 0 1 7 4 5 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 7113276696865 0 1 7 4 5 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 10477123182625 0 1 5 4 6 7 8 9 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_0 G b0_3))
                              · exact Or.inr (fast10 167633446346785 0 1 7 6 4 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                        · exact Or.inr (fast10 167633983086625 0 1 4 6 7 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                      · exact Or.inr (fast10 169325669746465 0 1 7 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e12 G with r1_4|b1_4
                  · rcases e28 G with r3_4|b3_4
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 287919470625 0 1 8 9 5 4 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_0 G r0_6))
                      · exact Or.inr (fast10 95140404282145 0 1 2 3 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 11649931363105 0 1 2 3 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 76375407604240 1 2 3 11 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_1 G b1_4))
            · rcases e11 G with r1_3|b1_3
              · rcases e23 G with r2_7|b2_7
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 652957005345 0 1 3 5 4 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 88248699816225 0 1 8 9 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 169905490296865 0 1 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169347144712225 0 1 7 6 8 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 57546815054080 2 3 11 10 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
              · exact Or.inr (fast10 57546815053840 1 3 11 10 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
      · rcases e49 G with r6_9|b6_9
        · rcases e1 G with r0_3|b0_3
          · exact Or.inl (fast9 287855580705 0 1 8 9 6 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
          · rcases e26 G with r2_10|b2_10
            · rcases e39 G with r4_9|b4_9
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57793087825185 0 1 11 10 2 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                · rcases e53 G with r7_9|b7_9
                  · rcases e24 G with r2_8|b2_8
                    · rcases e13 G with r1_5|b1_5
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 483590030625 0 1 5 3 2 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 620492113185 0 1 5 3 2 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167469468878625 0 1 5 4 9 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 130360851055905 0 1 5 3 2 10 11 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_0 G r0_9))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 633629333025 0 1 8 5 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 167156711268385 0 1 7 6 4 5 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                      · exact Or.inr (fast10 167157530140705 0 1 5 4 6 7 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                    · exact Or.inr (fast10 52812902148385 0 1 11 5 4 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 64362069164065 0 1 11 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 167569021837345 0 1 7 6 4 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
            · exact Or.inr (fast10 134141297658145 0 1 7 6 4 5 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 169686482747425 0 1 7 8 9 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
  · rcases e43 G with r5_7|b5_7
    · rcases e59 G with r9_11|b9_11
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 654282076785 0 2 3 5 7 6 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_1 G r1_6) r1_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e39 G with r4_9|b4_9
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 149053992088065 0 2 3 5 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
            · rcases e44 G with r5_8|b5_8
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 74010884213025 0 1 10 11 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 113606184175905 0 1 8 5 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 14618495265 0 1 8 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 132366602602785 0 1 8 4 5 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 15191008545 0 1 8 4 2 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 427086350625 0 1 8 4 5 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 141370582106145 0 1 8 4 5 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 149067046060065 0 1 8 4 5 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 495537391905 0 1 8 4 5 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 158617445955105 0 1 8 9 4 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 186333733610785 0 1 7 6 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 130039697934625 0 1 7 9 8 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 134141297658145 0 1 7 6 4 5 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_0 G b0_10))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 289464682785 0 1 8 9 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 158892319667745 0 1 8 5 4 2 3 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 r9_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 169832469594145 0 1 7 6 4 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 94845770172705 0 1 8 9 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 186187713544225 0 1 7 6 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e2 G with r0_4|b0_4
                · rcases e33 G with r3_9|b3_9
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 14301100065 0 1 8 6 7 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_4 (r4_0 G r0_4))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 289111898145 0 1 8 9 7 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_4 (r4_0 G r0_4))
                      · exact Or.inr (fast10 169622049425185 0 1 7 9 8 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169831652687905 0 1 6 4 5 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 113284117845025 0 1 6 2 3 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
          · rcases e32 G with r3_8|b3_8
            · rcases e13 G with r1_5|b1_5
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 149052548597025 0 1 5 3 2 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 141368856298785 0 1 8 3 2 4 5 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_0 G r0_9))
                  · exact Or.inr (fast10 134141300008225 0 1 7 6 2 3 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 130038894922000 1 5 4 9 8 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_1 G b1_6))
            · exact Or.inr (fast10 169768045084705 0 1 7 6 4 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 134729701549345 0 1 7 6 2 3 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
    · exact Or.inr (fast10 169325701203745 0 1 7 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_319 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (r1_8 : G.red 1 8) (r2_4 : G.red 2 4) (r3_5 : G.red 3 5) (b0_9 : G.blue 0 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e22 G with r2_6|b2_6
  · rcases e47 G with r5_11|b5_11
    · rcases e28 G with r3_4|b3_4
      · rcases e5 G with r0_7|b0_7
        · exact Or.inl (fast9 290318214945 0 1 8 9 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 111338444589345 0 1 8 9 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e10 G with r1_2|b1_2
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 289781344545 0 1 8 9 5 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 113537466239265 0 1 8 9 5 11 10 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e12 G with r1_4|b1_4
                  · rcases e3 G with r0_5|b0_5
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 551745176865 0 1 4 3 2 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_0 G r0_5))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 581524718625 0 1 4 2 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 151045417420065 0 1 4 3 2 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 148721842021665 0 1 8 9 2 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 148435773699105 0 1 3 2 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 289752483105 0 1 8 9 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e55 G with r7_11|b7_11
                                        · exact Or.inl (fast9 105555135052065 0 1 3 4 5 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                        · rcases e32 G with r3_8|b3_8
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 113249837398305 0 1 3 4 5 11 10 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_0 G r0_2))
                                            · rcases e26 G with r2_10|b2_10
                                              · exact Or.inl (fast9 148794856453665 0 1 3 8 9 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                              · rcases e13 G with r1_5|b1_5
                                                · rcases e18 G with r1_10|b1_10
                                                  · exact Or.inl (fast9 74247104915745 0 1 10 11 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                  · rcases e44 G with r5_8|b5_8
                                                    · rcases e43 G with r5_7|b5_7
                                                      · exact Or.inl (fast9 363051628065 0 1 3 8 9 2 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                                      · rcases e51 G with r6_11|b6_11
                                                        · rcases e49 G with r6_9|b6_9
                                                          · exact Or.inl (fast9 141171406947105 0 1 2 3 8 9 6 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                                          · rcases e57 G with r8_11|b8_11
                                                            · exact Or.inl (fast9 106133030188065 0 1 3 2 6 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                                            · exact Or.inr (fast10 169841097244705 0 1 7 5 4 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                                        · exact Or.inr (fast10 132668155297825 0 1 7 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                    · exact Or.inr (fast10 7323733411105 0 1 7 3 2 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 10584497354785 0 1 5 4 6 7 3 2 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 130469094326305 0 1 7 6 4 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 76594417119265 0 1 3 11 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 9522754569505 0 1 7 3 2 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 130430439622945 0 1 7 6 4 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 132668656410625 0 5 4 6 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 132668654313505 0 1 4 6 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · rcases e38 G with r4_8|b4_8
              · rcases e46 G with r5_10|b5_10
                · rcases e39 G with r4_9|b4_9
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 105568019941665 0 1 8 4 5 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 113262722287905 0 1 8 4 5 11 10 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_0 G r0_2))
                      · exact Or.inr (fast10 97484600787745 0 1 2 3 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 95041872216865 0 1 2 3 11 10 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 94560843219745 0 1 2 3 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 94590900650785 0 1 2 3 11 10 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 132668117573665 0 1 7 6 4 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 132668123840545 0 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 132668117247265 0 1 7 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_320 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (r1_8 : G.red 1 8) (r2_4 : G.red 2 4) (b3_5 : G.blue 3 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · rcases e53 G with r7_9|b7_9
    · rcases e6 G with r0_8|b0_8
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 150978422833665 0 2 4 5 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e17 G with r1_9|b1_9
          · rcases e30 G with r3_6|b3_6
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 10101901850145 0 1 9 5 4 2 3 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_10 (r10_0 G r0_10))
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 150920861452065 0 1 8 9 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 289206269985 0 1 8 9 7 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_0 G r0_4))
                  · exact Or.inr (fast10 111051556947745 0 1 7 6 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
            · rcases e41 G with r4_11|b4_11
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 10183373129505 0 1 8 9 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 150840409523745 0 1 9 7 6 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) r2_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 150840325658145 0 1 9 7 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 150976697152065 0 2 3 1 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 129949688662305 0 1 9 7 6 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_2 G r2_4) (r2_0 G r0_2))
                            · rcases e25 G with r2_9|b2_9
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 113883209859105 0 1 8 5 4 11 10 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_0 G r0_9))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 150920862565665 0 1 8 9 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 151127018767905 0 1 8 5 4 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 59672004993280 2 3 11 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                              · rcases e47 G with r5_11|b5_11
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 105840884815905 0 1 8 9 5 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 167569021510945 0 1 7 6 2 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                · exact Or.inr (fast10 132668123848960 2 3 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 150993877008945 0 2 1 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 75894915346960 1 2 3 11 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                      · exact Or.inr (fast10 132668150793505 0 1 7 3 2 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e24 G with r2_8|b2_8
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 289213516065 0 1 8 9 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 150856439039265 0 1 9 8 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 151002464584305 0 2 4 5 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 426618915105 0 1 8 6 7 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                            · rcases e25 G with r2_9|b2_9
                              · rcases e10 G with r1_2|b1_2
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 10309940282145 0 1 2 4 5 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 151047294419745 0 1 2 4 5 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e2 G with r0_4|b0_4
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 344728246305 0 1 6 7 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e57 G with r8_11|b8_11
                                          · exact Or.inl (fast9 151075480142625 0 1 2 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e22 G with r2_6|b2_6
                                            · exact Or.inl (fast9 495624717345 0 1 8 2 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                            · rcases e9 G with r0_11|b0_11
                                              · rcases e40 G with r4_10|b4_10
                                                · exact Or.inl (fast9 167486551425825 0 1 2 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e58 G with r9_10|b9_10
                                                  · exact Or.inl (fast9 167619695281185 0 1 8 2 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                                  · exact Or.inr (fast10 146680015233280 2 3 5 4 10 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                                              · rcases e39 G with r4_9|b4_9
                                                · rcases e33 G with r3_9|b3_9
                                                  · rcases e38 G with r4_8|b4_8
                                                    · rcases e46 G with r5_10|b5_10
                                                      · exact Or.inl (fast9 10264980701985 0 1 2 3 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                      · rcases e59 G with r9_11|b9_11
                                                        · exact Or.inl (fast9 151131315831585 0 1 2 8 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                                        · exact Or.inr (fast10 184272155901985 0 1 7 6 4 5 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 185851881935905 0 1 6 2 3 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                                  · exact Or.inr (fast10 186332917030945 0 1 6 4 5 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 176510328067105 0 1 6 2 3 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_8 G) b8_11 (b11_0 G b0_11))
                                      · exact Or.inr (fast10 129764729454625 0 1 7 6 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 113286897283600 1 2 3 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                              · exact Or.inr (fast10 186333452588560 1 7 6 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e26 G with r2_10|b2_10
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 383382915105 0 1 6 7 9 5 4 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_8 (r8_0 G r0_8))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 111684047864865 0 1 8 2 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 10127537436705 0 1 9 5 4 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) r2_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 94589198835745 0 1 6 7 11 10 8 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                                · exact Or.inr (fast10 130038785155105 0 1 6 9 8 10 11 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                            · exact Or.inr (fast10 131942274410785 0 1 7 6 4 5 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 131980929114145 0 1 7 6 4 5 11 10 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_0 G b0_3))
                    · exact Or.inr (fast10 132668122488865 0 1 7 6 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · rcases e1 G with r0_3|b0_3
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 151002464584305 0 2 4 5 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 185852417566480 1 7 6 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 113284930185505 0 1 7 6 4 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 132667837538320 1 7 6 4 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 150676921741345 0 1 7 6 4 5 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
    · rcases e27 G with r2_11|b2_11
      · exact Or.inl (fast9 150920861452065 0 1 8 9 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_0 G r0_10))
      · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
  · rcases e53 G with r7_9|b7_9
    · rcases e27 G with r2_11|b2_11
      · rcases e33 G with r3_9|b3_9
        · rcases e6 G with r0_8|b0_8
          · rcases e42 G with r5_6|b5_6
            · exact Or.inl (fast9 289213516065 0 1 8 9 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 74255697315105 0 1 10 11 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e38 G with r4_8|b4_8
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 383376713505 0 1 6 7 9 3 2 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_4 r4_8 (r8_0 G r0_8))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 496220005665 0 1 8 4 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                      · rcases e17 G with r1_9|b1_9
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 426618915105 0 1 8 6 7 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 130030140721185 0 1 8 9 5 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 123433074120225 0 1 8 9 3 2 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                · rcases e25 G with r2_9|b2_9
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 289743132705 0 1 8 9 3 6 7 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_0 G r0_4))
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 495540847905 0 1 8 3 2 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_7 r7_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e39 G with r4_9|b4_9
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 148859277019425 0 1 8 4 5 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 11648830369825 0 1 7 6 4 5 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                        · exact Or.inr (fast10 169758641569825 0 1 6 3 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 11583582660385 0 1 6 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 129764729454625 0 1 7 6 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 111274189484065 0 1 9 8 10 11 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e41 G with r4_11|b4_11
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 148723275401505 0 1 8 9 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 123433075103265 0 1 8 9 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 113250648282145 0 1 7 2 3 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 169325922641185 0 1 6 7 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 73669302441505 0 1 10 11 3 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 426618915105 0 1 8 6 7 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                  · exact Or.inr (fast10 169347145695265 0 1 7 6 8 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 150676921741345 0 1 7 6 4 5 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · exact Or.inr (fast10 11584405860385 0 1 7 6 4 5 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
      · exact Or.inr (fast10 169325669742625 0 1 7 6 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e27 G with r2_11|b2_11
      · rcases e14 G with r1_6|b1_6
        · rcases e6 G with r0_8|b0_8
          · rcases e21 G with r2_5|b2_5
            · rcases e2 G with r0_4|b0_4
              · rcases e17 G with r1_9|b1_9
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 589541955105 0 1 6 7 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 111051807459105 0 1 6 7 10 11 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_4 G) (r4_0 G r0_4))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 443511539745 0 1 6 7 5 9 8 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_2 G r2_8) r2_4 (r4_0 G r0_4))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 589542262305 0 1 6 7 4 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 88550472156705 0 1 6 7 11 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 70957212763425 0 1 6 11 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 589542327585 0 1 6 7 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 169325736973345 0 1 7 2 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169325701203745 0 1 7 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 11034650048545 0 1 7 6 4 5 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 169532114501665 0 1 9 7 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 130039540252705 0 1 7 9 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 169325669746465 0 1 7 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 150676921741345 0 1 7 6 4 5 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 148721838197025 0 1 8 9 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
          · rcases e24 G with r2_8|b2_8
            · rcases e25 G with r2_9|b2_9
              · rcases e2 G with r0_4|b0_4
                · rcases e47 G with r5_11|b5_11
                  · rcases e32 G with r3_8|b3_8
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 74174094181665 0 1 10 11 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e7 G with r0_9|b0_9
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 129755265979425 0 1 8 2 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · rcases e38 G with r4_8|b4_8
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 76486508939265 0 4 5 11 10 7 6 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_9 (r9_0 G r0_9))
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 427757405985 0 1 8 4 5 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 106184481998625 0 1 8 4 5 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 11584405860385 0 1 7 6 4 5 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 11365616422945 0 1 6 7 9 8 4 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 132667300667425 0 1 6 4 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 123368649610785 0 1 9 8 3 2 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 11202441344545 0 1 9 7 6 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 11365616545825 0 1 6 7 9 8 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                  · rcases e22 G with r2_6|b2_6
                    · rcases e1 G with r0_3|b0_3
                      · rcases e32 G with r3_8|b3_8
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 14873609505 0 1 8 3 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 167138660074785 0 1 8 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e33 G with r3_9|b3_9
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 14621951265 0 1 8 3 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 70862674421025 0 1 8 11 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 169841853202465 0 1 6 4 5 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                  · exact Or.inr (fast10 11584405860385 0 1 7 6 4 5 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 169326457161505 0 1 6 4 5 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 186334527619105 0 1 6 4 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 11365616545825 0 1 6 7 9 8 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 8067082657825 0 1 6 7 9 8 10 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                    · exact Or.inr (fast10 134141300008225 0 1 7 6 2 3 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 130039540252705 0 1 7 9 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 11583582660385 0 1 6 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 169695281973025 0 1 6 7 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 169325669742625 0 1 7 6 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_321 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (r1_8 : G.red 1 8) (b2_4 : G.blue 2 4) (r5_7 : G.red 5 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · rcases e17 G with r1_9|b1_9
    · rcases e51 G with r6_11|b6_11
      · exact Or.inl (fast9 150922589110305 0 1 8 9 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e53 G with r7_9|b7_9
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 289111771425 0 1 8 9 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e44 G with r5_8|b5_8
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 358214568225 0 1 8 5 9 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
              · rcases e39 G with r4_9|b4_9
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 427219552545 0 1 8 5 4 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 150922204741665 0 1 8 9 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e33 G with r3_9|b3_9
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 10322824200225 0 1 8 5 4 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 151060178337825 0 1 8 5 4 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 150989579511585 0 1 8 5 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_9 (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 495336851745 0 1 8 6 7 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e3 G with r0_5|b0_5
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 482166081825 0 1 6 7 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e19 G with r1_11|b1_11
                                          · exact Or.inl (fast9 57655646652705 0 1 11 10 5 4 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 495368309025 0 1 8 5 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e12 G with r1_4|b1_4
                                              · exact Or.inl (fast9 10191966253665 0 2 3 9 8 1 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                                              · exact Or.inr (fast10 95140656071440 1 4 2 3 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                                      · exact Or.inr (fast10 129764730406945 0 1 7 6 8 10 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 150676915578145 0 1 7 6 2 3 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 495368309025 0 1 8 5 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 62016200515840 2 3 11 7 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
                                · exact Or.inr (fast10 9939435611425 0 1 7 6 2 3 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_0 G b0_8))
                        · rcases e12 G with r1_4|b1_4
                          · rcases e9 G with r0_11|b0_11
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 10331414003745 0 1 4 5 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 151068768141345 0 1 4 5 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e21 G with r2_5|b2_5
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 167400650798625 0 1 4 9 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 435675171105 0 1 4 5 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e6 G with r0_8|b0_8
                                          · rcases e48 G with r6_8|b6_8
                                            · exact Or.inl (fast9 298341042465 0 1 4 9 8 6 7 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_0 G r0_2))
                                            · rcases e3 G with r0_5|b0_5
                                              · rcases e27 G with r2_11|b2_11
                                                · exact Or.inl (fast9 150929452238625 0 1 4 9 8 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_0 G r0_10))
                                                · rcases e1 G with r0_3|b0_3
                                                  · rcases e14 G with r1_6|b1_6
                                                    · exact Or.inl (fast9 344729229345 0 1 6 7 9 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                                    · rcases e19 G with r1_11|b1_11
                                                      · exact Or.inl (fast9 151002463601265 0 2 5 4 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_0 G r0_10))
                                                      · exact Or.inr (fast10 186333448660240 1 7 6 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                                                  · exact Or.inr (fast10 113903405147425 0 1 7 6 2 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                                              · exact Or.inr (fast10 148434986812705 0 1 7 3 2 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                          · exact Or.inr (fast10 150676915578145 0 1 7 6 2 3 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 146460375589120 2 3 9 8 10 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
                                  · exact Or.inr (fast10 146460975243520 2 3 9 8 10 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                            · exact Or.inr (fast10 186333733610785 0 1 7 6 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 148806272434960 1 4 2 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                      · exact Or.inr (fast10 132668117247265 0 1 7 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · rcases e11 G with r1_3|b1_3
                  · rcases e9 G with r0_11|b0_11
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 167483981955105 0 1 8 5 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 435679736385 0 2 3 1 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 113903405781025 0 1 7 6 3 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                    · exact Or.inr (fast10 186333733998625 0 1 7 6 3 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 148806272557840 1 3 2 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
            · rcases e11 G with r1_3|b1_3
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 435679736385 0 2 3 1 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                · rcases e24 G with r2_8|b2_8
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 516811667745 0 1 3 6 7 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                    · exact Or.inr (fast10 113284939927585 0 1 7 6 3 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 87996172494625 0 1 7 6 11 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 148462680417040 1 3 2 4 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
        · rcases e11 G with r1_3|b1_3
          · rcases e2 G with r0_4|b0_4
            · rcases e46 G with r5_10|b5_10
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 150907974215505 0 4 5 9 1 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_1 G r1_9) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e29 G with r3_5|b3_5
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 94781345663265 0 1 9 8 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 225040173345 0 1 9 8 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 289464682785 0 1 8 9 6 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 94845770172705 0 1 8 9 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                            · rcases e6 G with r0_8|b0_8
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 590112371745 0 1 3 2 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167559566471745 0 2 3 1 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e34 G with r3_10|b3_10
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 7984350857505 0 1 8 9 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 186333733979425 0 1 7 6 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 184272149308705 0 1 7 6 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 141399786092065 0 1 7 6 4 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 129764730406945 0 1 7 6 8 10 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
              · exact Or.inr (fast10 62016452174080 2 3 11 6 7 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
            · exact Or.inr (fast10 130039530817825 0 1 7 9 8 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
          · rcases e47 G with r5_11|b5_11
            · rcases e39 G with r4_9|b4_9
              · rcases e21 G with r2_5|b2_5
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 10183374112545 0 1 8 9 4 5 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_0 G r0_10))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e6 G with r0_8|b0_8
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 150922741481505 0 1 8 9 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 287886903585 0 1 8 9 4 5 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 289648511265 0 1 8 9 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 151002463601265 0 2 5 4 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 186334555939600 1 3 2 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 150676915451425 0 1 7 6 4 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (fast10 57610419708160 2 3 11 10 8 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                · exact Or.inr (fast10 57610420691200 2 3 11 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
              · exact Or.inr (fast10 148806272557840 1 3 2 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
            · exact Or.inr (fast10 113905222558480 1 3 2 4 5 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_1 G b1_7))
    · exact Or.inr (fast10 132667832296720 1 7 6 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
  · rcases e33 G with r3_9|b3_9
    · rcases e48 G with r6_8|b6_8
      · exact Or.inl (fast9 495336851745 0 1 8 6 7 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
      · rcases e38 G with r4_8|b4_8
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 495537391905 0 1 8 4 5 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_7 r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
          · rcases e22 G with r2_6|b2_6
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 225358186785 0 1 9 8 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
              · exact Or.inr (fast10 169532107163425 0 1 9 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169622049425185 0 1 7 9 8 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 169347138357025 0 1 7 6 8 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 11584399570465 0 1 7 6 4 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))

theorem b910_322 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (r1_8 : G.red 1 8) (b2_4 : G.blue 2 4) (b5_7 : G.blue 5 7) (r0_8 : G.red 0 8) (r1_9 : G.red 1 9) (r6_9 : G.red 6 9) (r0_10 : G.red 0 10) (r3_4 : G.red 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e27 G with r2_11|b2_11
  · exact Or.inl (fast9 150839255983905 0 1 9 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
  · rcases e7 G with r0_9|b0_9
    · rcases e47 G with r5_11|b5_11
      · rcases e31 G with r3_7|b3_7
        · exact Or.inl (fast9 151046574846465 0 2 3 7 6 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 150839326298145 0 1 9 6 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_3 G r3_6) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e39 G with r4_9|b4_9
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 74079601658145 0 1 10 11 5 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 150839259190305 0 1 9 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (fast10 132668405735680 2 4 5 7 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
            · exact Or.inr (fast10 186333990887680 2 3 6 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
      · rcases e53 G with r7_9|b7_9
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 356556179745 0 1 8 6 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e11 G with r1_3|b1_3
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 151045532823585 0 1 3 4 5 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e3 G with r0_5|b0_5
                · rcases e55 G with r7_11|b7_11
                  · exact Or.inl (fast9 151047294431265 0 1 3 4 5 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 414587304225 0 1 3 4 5 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · rcases e58 G with r9_10|b9_10
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 414335645985 0 1 3 4 5 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 111338437708065 0 1 8 9 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 10475430752865 0 2 3 4 5 1 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) (r5_1 G r1_5) r1_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                            · exact Or.inr (fast10 113286895064080 1 5 4 2 3 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                      · exact Or.inr (fast10 57546783596800 2 3 11 10 9 8 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_2 G b2_7))
                · exact Or.inr (fast10 129764730406945 0 1 7 6 8 10 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 113286898262800 1 3 2 4 5 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
        · rcases e30 G with r3_6|b3_6
          · rcases e11 G with r1_3|b1_3
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (fast9 150978670113345 0 2 3 1 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 10310191951905 0 1 3 4 5 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_0 G r0_10))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 151045532823585 0 1 3 4 5 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 589827551265 0 1 3 6 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e13 G with r1_5|b1_5
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 414587304225 0 1 3 4 5 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 453242007585 0 1 3 4 5 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_8 (r8_0 G r0_8))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 10183373125665 0 1 8 9 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 64362069172480 2 3 11 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_2 G b2_10))
                        · exact Or.inr (fast10 113905219359760 1 5 4 2 3 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_1 G b1_7))
                    · exact Or.inr (fast10 130039541205025 0 1 7 9 8 10 11 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 113905222558480 1 3 2 4 5 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_1 G b1_7))
          · exact Or.inr (fast10 186334527627520 2 3 6 4 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
    · exact Or.inr (fast10 132668054636065 0 1 7 5 4 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_323 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (r1_8 : G.red 1 8) (b2_4 : G.blue 2 4) (b5_7 : G.blue 5 7) (r0_8 : G.red 0 8) (r1_9 : G.red 1 9) (r6_9 : G.red 6 9) (r0_10 : G.red 0 10) (b3_4 : G.blue 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · rcases e19 G with r1_11|b1_11
    · rcases e31 G with r3_7|b3_7
      · exact Or.inl (fast9 151046567506545 0 2 3 7 6 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e30 G with r3_6|b3_6
        · exact Or.inl (fast9 151002527314545 0 2 3 6 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e39 G with r4_9|b4_9
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 151045414400625 0 2 3 5 4 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e3 G with r0_5|b0_5
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 92938806768225 0 2 3 10 11 1 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e53 G with r7_9|b7_9
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 57657345441825 0 1 11 10 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 57657093783585 0 1 11 10 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 151046569787505 0 5 4 7 6 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 57657946079265 0 1 11 10 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 57657945096225 0 1 11 10 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                · rcases e25 G with r2_9|b2_9
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 74174095163985 0 2 10 11 1 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_1 G r1_11) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e1 G with r0_3|b0_3
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 151003332608625 0 2 7 6 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e59 G with r9_11|b9_11
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 151002463601265 0 2 5 4 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_0 G r0_10))
                                            · rcases e2 G with r0_4|b0_4
                                              · rcases e55 G with r7_11|b7_11
                                                · exact Or.inl (fast9 123443953541985 0 3 2 9 8 1 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                                · rcases e33 G with r3_9|b3_9
                                                  · rcases e42 G with r5_6|b5_6
                                                    · exact Or.inl (fast9 151046822428785 0 4 5 6 7 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_6 (r6_7 G) r7_9 (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
                                                    · rcases e58 G with r9_10|b9_10
                                                      · rcases e22 G with r2_6|b2_6
                                                        · exact Or.inl (fast9 57519930120225 0 1 11 10 9 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                                        · rcases e10 G with r1_2|b1_2
                                                          · exact Or.inl (fast9 95039046296385 0 3 2 1 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                                          · rcases e5 G with r0_7|b0_7
                                                            · rcases e11 G with r1_3|b1_3
                                                              · exact Or.inl (fast9 95039046300225 0 2 3 1 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                                              · rcases e12 G with r1_4|b1_4
                                                                · exact Or.inl (fast9 150907976561265 0 2 3 9 5 4 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_11 (r11_10 G) (r10_0 G r0_10))
                                                                · rcases e44 G with r5_8|b5_8
                                                                  · rcases e41 G with r4_11|b4_11
                                                                    · exact Or.inl (fast9 106047042066465 0 1 8 5 4 11 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                                                    · rcases e48 G with r6_8|b6_8
                                                                      · exact Or.inl (fast9 53084057567265 0 1 11 9 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                                      · exact Or.inr (fast10 113286897283600 1 2 3 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                                                                  · exact Or.inr (fast10 113285476790800 1 2 3 6 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_1 G b1_4))
                                                            · exact Or.inr (fast10 167128575853345 0 1 2 3 4 5 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                                      · rcases e24 G with r2_8|b2_8
                                                        · rcases e38 G with r4_8|b4_8
                                                          · exact Or.inl (fast9 53081510794785 0 1 11 9 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                                          · exact Or.inr (fast10 130105458499840 2 3 4 8 9 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5))
                                                        · exact Or.inr (fast10 132604519194880 2 3 4 5 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                                                  · exact Or.inr (fast10 111276037054720 2 3 9 8 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                                              · exact Or.inr (fast10 113250580191265 0 1 7 6 3 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 59672823865600 2 3 11 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                                      · rcases e51 G with r6_11|b6_11
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 151058416730145 0 1 8 5 4 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                                          · exact Or.inr (fast10 8827036870945 0 1 7 6 4 5 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 131942305868065 0 1 7 5 4 6 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 132668405735680 2 4 5 7 6 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                          · exact Or.inr (fast10 150634070636065 0 1 7 5 4 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                      · exact Or.inr (fast10 185818409170465 0 1 7 5 4 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e47 G with r5_11|b5_11
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 140945063807265 0 1 9 6 7 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 106184484341025 0 1 8 3 2 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 148723527059745 0 1 8 9 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 123433157985825 0 1 8 9 6 2 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) r2_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                · exact Or.inr (fast10 130039530817825 0 1 7 9 8 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
                            · exact Or.inr (fast10 57610452148480 2 3 11 10 8 9 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6))
                      · exact Or.inr (fast10 76375410745600 2 3 5 11 10 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                    · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
              · rcases e50 G with r6_10|b6_10
                · rcases e53 G with r7_9|b7_9
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 10322825183265 0 1 8 4 5 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 113284940910625 0 1 7 6 3 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 130039541235745 0 1 7 9 8 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 111051557926945 0 1 7 6 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
          · rcases e27 G with r2_11|b2_11
            · rcases e1 G with r0_3|b0_3
              · rcases e10 G with r1_2|b1_2
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 76454720570145 0 1 2 11 10 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 76456440890145 0 1 2 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 151002464396145 0 3 2 5 9 8 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_10 G) (r10_0 G r0_10))
                      · exact Or.inr (fast10 57610957431040 2 3 11 10 8 9 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5))
                · exact Or.inr (fast10 76375802786320 1 2 3 11 10 8 9 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_1 G b1_7))
              · exact Or.inr (fast10 167568958922785 0 1 7 5 4 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
            · exact Or.inr (fast10 186333990887680 2 3 6 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
    · rcases e33 G with r3_9|b3_9
      · rcases e24 G with r2_8|b2_8
        · rcases e37 G with r4_7|b4_7
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 207891040545 0 1 9 5 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 241935190305 0 1 9 6 7 4 5 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_0 G r0_2))
              · exact Or.inr (fast10 185852419786000 1 7 6 3 2 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_1 G b1_11))
          · rcases e55 G with r7_11|b7_11
            · exact Or.inl (fast9 150987260052225 0 8 2 3 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e25 G with r2_9|b2_9
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 150989582042145 0 1 8 2 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e53 G with r7_9|b7_9
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 151058412229665 0 1 8 2 3 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 151058302129185 0 1 8 2 3 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e42 G with r5_6|b5_6
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 633096655905 0 1 8 2 3 7 6 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_0 G r0_9))
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 10320814298145 0 1 8 2 3 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                                · rcases e3 G with r0_5|b0_5
                                  · exact Or.inl (fast9 427224486945 0 1 8 2 3 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 10322819699745 0 1 8 2 3 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                                      · exact Or.inr (fast10 111051557926945 0 1 7 6 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 129743322694945 0 1 7 3 2 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 10322819699745 0 1 8 2 3 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 150929448068865 0 5 4 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e59 G with r9_11|b9_11
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 10320814298145 0 1 8 2 3 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                                      · rcases e4 G with r0_6|b0_6
                                        · rcases e54 G with r7_10|b7_10
                                          · exact Or.inl (fast9 10323071357985 0 1 8 2 3 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_0 G r0_10))
                                          · rcases e1 G with r0_3|b0_3
                                            · rcases e38 G with r4_8|b4_8
                                              · exact Or.inl (fast9 500521316865 0 2 3 8 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                              · rcases e23 G with r2_7|b2_7
                                                · exact Or.inl (fast9 495374042145 0 1 8 2 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                                · rcases e2 G with r0_4|b0_4
                                                  · rcases e31 G with r3_7|b3_7
                                                    · exact Or.inl (fast9 564369380385 0 1 8 2 3 7 6 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_4 G r4_9) (r4_0 G r0_4))
                                                    · rcases e44 G with r5_8|b5_8
                                                      · exact Or.inl (fast9 500520333825 0 2 3 8 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                                      · rcases e58 G with r9_10|b9_10
                                                        · rcases e10 G with r1_2|b1_2
                                                          · rcases e57 G with r8_11|b8_11
                                                            · exact Or.inl (fast9 106055637418785 0 1 2 3 8 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 r8_11 (r11_9 G r9_11) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                                            · rcases e9 G with r0_11|b0_11
                                                              · rcases e46 G with r5_10|b5_10
                                                                · exact Or.inl (fast9 10329405211425 0 1 2 3 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
                                                                · rcases e5 G with r0_7|b0_7
                                                                  · rcases e30 G with r3_6|b3_6
                                                                    · exact Or.inl (fast9 482740814625 0 1 2 3 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                                                    · exact Or.inr (fast10 185852419786000 1 7 6 3 2 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                                                                  · exact Or.inr (fast10 61575494259745 0 1 11 2 3 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                                              · exact Or.inr (fast10 185818412373025 0 1 7 2 3 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                                                          · exact Or.inr (fast10 148462680420880 1 2 3 4 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                                                        · exact Or.inr (fast10 186397829186320 1 7 2 3 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
                                                  · exact Or.inr (fast10 113250647299105 0 1 7 2 3 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 148434981267745 0 1 7 4 5 6 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 150634070636065 0 1 7 5 4 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 184272724107520 2 3 4 5 7 6 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_2 G b2_11))
                                · exact Or.inr (fast10 111051557926945 0 1 7 6 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e42 G with r5_6|b5_6
                              · exact Or.inl (fast9 427224486945 0 1 8 2 3 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                              · exact Or.inr (fast10 185852416587280 1 7 6 5 4 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 94588948283425 0 1 7 6 11 10 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) b3_4 (b4_5 G) (b5_0 G b0_5))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 564629885985 0 1 8 2 3 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_0 G r0_5))
                          · exact Or.inr (fast10 95138704064545 0 1 7 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 186333448783120 1 7 6 3 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e42 G with r5_6|b5_6
                      · rcases e2 G with r0_4|b0_4
                        · exact Or.inl (fast9 433918129185 0 1 3 2 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 130039530817825 0 1 7 9 8 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_0 G b0_4))
                      · exact Or.inr (fast10 57610419708160 2 3 11 10 8 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                    · exact Or.inr (fast10 186334477296400 1 3 2 4 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 186333401470480 1 7 5 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
        · rcases e42 G with r5_6|b5_6
          · rcases e5 G with r0_7|b0_7
            · rcases e9 G with r0_11|b0_11
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 167413620867105 0 1 8 9 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e58 G with r9_10|b9_10
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 150920946450465 0 1 8 9 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 494027442465 0 1 8 4 5 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_6 r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 10475429769825 0 2 3 5 4 1 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 290320311585 0 1 8 9 2 3 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 186333401470480 1 7 5 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                        · exact Or.inr (fast10 185852417566480 1 7 6 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 186397825979920 1 7 5 4 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 185852634687265 0 1 7 5 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 57198773827105 0 1 11 10 8 2 3 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_0 G b0_7))
          · exact Or.inr (fast10 185852416583440 1 7 6 5 4 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_1 G b1_11))
      · exact Or.inr (fast10 186333401474320 1 7 5 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
  · exact Or.inr (fast10 132668054659105 0 1 7 5 4 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_324 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (r1_8 : G.red 1 8) (b2_4 : G.blue 2 4) (b5_7 : G.blue 5 7) (r0_8 : G.red 0 8) (_r1_9 : G.red 1 9) (r6_9 : G.red 6 9) (b0_10 : G.blue 0 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e42 G with r5_6|b5_6
  · rcases e33 G with r3_9|b3_9
    · rcases e22 G with r2_6|b2_6
      · rcases e28 G with r3_4|b3_4
        · exact Or.inl (fast9 287904782625 0 1 8 9 3 4 5 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_0 G r0_2))
        · rcases e13 G with r1_5|b1_5
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 482482620705 0 1 5 4 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 508218607905 0 1 5 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · rcases e59 G with r9_11|b9_11
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 113593365334305 0 1 5 6 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_9 r9_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · rcases e7 G with r0_9|b0_9
                    · rcases e39 G with r4_9|b4_9
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 130332195029025 0 1 5 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 345614084385 0 1 5 4 9 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_3 G r3_9) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 111531714185505 0 1 5 4 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 105898730326305 0 1 5 4 9 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 451030766625 0 1 6 2 3 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 169325920421665 0 1 6 7 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169342781523745 0 1 7 8 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169686373664545 0 1 7 8 9 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 132668050400545 0 1 7 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · rcases e32 G with r3_8|b3_8
                  · rcases e11 G with r1_3|b1_3
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 494030898465 0 1 8 3 2 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e26 G with r2_10|b2_10
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 132216278890785 0 1 3 9 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 111639092278305 0 1 3 2 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 134729708142625 0 1 7 6 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 113611280914465 0 1 7 8 9 11 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_4 (b4_0 G b0_4))
                    · exact Or.inr (fast10 169906222216225 0 1 3 2 4 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169905416856865 0 1 7 4 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 169325951878945 0 1 5 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 169325701203745 0 1 7 5 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 11584336655905 0 1 7 5 4 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
  · exact Or.inr (fast10 169325668763425 0 1 7 6 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_325 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (b1_8 : G.blue 1 8) (r2_5 : G.red 2 5) (r3_7 : G.red 3 7) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (r3_5 : G.red 3 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e48 G with r6_8|b6_8
  · exact Or.inl (fast9 654567494145 0 2 4 5 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
  · rcases e14 G with r1_6|b1_6
    · exact Or.inl (fast9 619608233505 0 1 6 7 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
    · rcases e46 G with r5_10|b5_10
      · rcases e51 G with r6_11|b6_11
        · exact Or.inl (fast9 113869338980865 0 2 3 7 6 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_0 G r0_9))
        · rcases e39 G with r4_9|b4_9
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 57793085728545 0 1 11 10 5 3 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 (r9_0 G r0_9))
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 7216710562305 0 2 3 7 6 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 95177556898305 0 2 3 7 11 10 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_9 (r9_0 G r0_9))
                · rcases e13 G with r1_5|b1_5
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 620491990305 0 1 5 4 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 151075478111265 0 1 5 2 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_4 r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 654717510945 0 1 5 4 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 151066888307745 0 1 5 2 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 277179889185 0 1 5 9 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e43 G with r5_7|b5_7
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 151114132899105 0 1 5 3 2 4 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 10194108053025 0 1 5 9 8 2 3 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 r7_10 (r10_0 G r0_10))
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 619888273185 0 1 5 6 7 3 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 r4_9 (r9_0 G r0_9))
                                          · rcases e11 G with r1_3|b1_3
                                            · exact Or.inl (fast9 10329405207585 0 1 3 2 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_0 G r0_10))
                                            · rcases e25 G with r2_9|b2_9
                                              · rcases e27 G with r2_11|b2_11
                                                · exact Or.inl (fast9 151002463602465 0 1 5 4 9 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_10 G) (r10_0 G r0_10))
                                                · exact Or.inr (fast10 97201988580385 0 1 3 2 11 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                              · exact Or.inr (fast10 167497181443105 0 1 3 2 9 8 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 113903510290465 0 1 7 5 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                                  · exact Or.inr (fast10 148804320428065 0 1 7 6 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e47 G with r5_11|b5_11
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 151002467803905 0 3 2 4 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 76382604405025 0 1 7 11 10 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 76484781303585 0 1 5 11 10 3 2 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_4 r4_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 185843827640080 1 7 6 4 5 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e6 G with r0_8|b0_8
                                      · rcases e4 G with r0_6|b0_6
                                        · exact Or.inl (fast9 277179889185 0 1 5 9 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 590293001505 0 1 5 4 2 3 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 150930418857505 0 1 7 9 8 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 123189131053345 0 1 7 6 4 5 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_0 G b0_8))
                                    · exact Or.inr (fast10 113284113279265 0 1 6 4 5 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 140760097388065 0 1 6 7 8 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 76374059057185 0 1 7 11 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e24 G with r2_8|b2_8
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 345899300385 0 1 5 4 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 517010118945 0 1 5 4 3 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 92979602683425 0 1 5 10 11 2 3 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 r7_9 (r9_0 G r0_9))
                                  · exact Or.inr (fast10 169612637796385 0 1 8 9 6 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 654281033505 0 1 5 3 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 169622049425185 0 1 7 9 8 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169695030314785 0 1 7 6 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 99545581119265 0 1 6 7 11 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · rcases e25 G with r2_9|b2_9
                    · rcases e10 G with r1_2|b1_2
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 130395212366625 0 1 2 3 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                        · rcases e53 G with r7_9|b7_9
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167539433816865 0 1 2 3 7 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 619892466465 0 1 2 6 7 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                              · rcases e38 G with r4_8|b4_8
                                · rcases e4 G with r0_6|b0_6
                                  · exact Or.inl (fast9 483340469025 0 1 2 3 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 452321624865 0 1 2 3 7 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_0 G r0_8))
                                    · exact Or.inr (fast10 150676130002465 0 1 5 4 6 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                · exact Or.inr (fast10 111070691948560 1 5 4 8 10 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e28 G with r3_4|b3_4
                              · rcases e8 G with r0_10|b0_10
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 113868181685025 0 1 2 3 4 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_0 G r0_9))
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 619893449505 0 1 2 6 7 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 71032436381200 1 5 4 11 3 2 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))
                                · exact Or.inr (fast10 169841884659745 0 1 5 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 95221692186640 1 5 4 3 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))
                            · exact Or.inr (fast10 130406031818785 0 1 5 4 6 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e37 G with r4_7|b4_7
                          · rcases e44 G with r5_8|b5_8
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 130396017926400 2 3 7 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 620494205985 0 1 3 2 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 57795098837505 0 2 11 10 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                                  · rcases e1 G with r0_3|b0_3
                                    · exact Or.inl (fast9 436061049345 0 2 4 5 8 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 148459926890785 0 1 5 4 6 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 75894915346960 1 2 3 11 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                          · exact Or.inr (fast10 75894348132880 1 2 3 11 10 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_1 G b1_5))
                        · exact Or.inr (fast10 76373253763600 1 2 3 11 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                    · exact Or.inr (fast10 106215952840720 1 5 4 6 7 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
          · rcases e10 G with r1_2|b1_2
            · rcases e8 G with r0_10|b0_10
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 113869523534625 0 1 2 3 7 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_0 G r0_9))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 151075479896865 0 1 2 3 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 8316507931425 0 1 2 3 7 6 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_5 G r5_10) r5_9 (r9_0 G r0_9))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 10403761373985 0 1 2 3 7 8 9 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_0 G r0_10))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 150634543203105 0 1 2 3 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 10047664968705 0 9 8 2 3 7 6 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_0 G r0_10))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167127217619745 0 1 2 3 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 176365114857505 0 1 7 6 4 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 113284113279265 0 1 6 4 5 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e9 G with r0_11|b0_11
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 10378092233505 0 1 2 3 7 6 9 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_10 (r10_0 G r0_10))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 589492008225 0 1 3 7 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_2 G r2_7) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 57765790163200 2 3 11 10 6 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7))
                                    · exact Or.inr (fast10 57611240546320 1 3 11 10 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_1 G b1_7))
                                  · exact Or.inr (fast10 76528641114145 0 1 7 11 10 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 186333739221025 0 1 7 6 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 167568203948065 0 1 6 5 4 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                      · exact Or.inr (fast10 95138955722785 0 1 6 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
              · rcases e22 G with r2_6|b2_6
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 619893449505 0 1 2 6 7 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 169759455281185 0 1 7 6 8 9 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169612654511905 0 1 8 9 4 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 76375944344080 1 2 3 11 10 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_1 G b1_7))
      · rcases e24 G with r2_8|b2_8
        · rcases e2 G with r0_4|b0_4
          · rcases e10 G with r1_2|b1_2
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 482488173345 0 1 2 3 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · rcases e1 G with r0_3|b0_3
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 508157313825 0 1 2 3 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 167127499690785 0 1 2 5 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 158331693196065 0 1 2 4 5 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 167127652000545 0 1 2 4 5 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 167126847935265 0 1 2 7 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e33 G with r3_9|b3_9
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 620460540705 0 1 2 4 5 6 7 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_0 G r0_9))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 414620873505 0 1 2 4 5 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
                                    · rcases e25 G with r2_9|b2_9
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 74010885453345 0 1 10 11 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 111531719738145 0 1 2 3 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 482454627105 0 1 2 6 7 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                              · rcases e38 G with r4_8|b4_8
                                                · exact Or.inl (fast9 158909500637985 0 1 2 3 5 4 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                · exact Or.inr (fast10 129755430291745 0 1 8 4 5 10 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_0 G b0_6))
                                        · exact Or.inr (fast10 113611457953825 0 1 7 8 9 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_0 G b0_6))
                                      · exact Or.inr (fast10 150994843366945 0 1 7 8 9 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                                · exact Or.inr (fast10 130404389781520 1 7 6 4 5 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_1 G b1_8))
                        · exact Or.inr (fast10 57765822603520 2 3 11 10 5 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7))
                    · exact Or.inr (fast10 186179157164065 0 1 7 8 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 167413621891105 0 1 8 9 6 4 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 289466315265 0 2 8 9 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 76527868260880 1 2 3 11 10 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_1 G b1_8))
          · rcases e59 G with r9_11|b9_11
            · rcases e22 G with r2_6|b2_6
              · rcases e10 G with r1_2|b1_2
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 149053987898145 0 1 2 3 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 130332128067840 2 4 5 3 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 74010884335905 0 1 10 11 9 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 149052550693665 0 1 2 3 5 4 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                            · rcases e25 G with r2_9|b2_9
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 654529754145 0 1 4 2 6 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 151114134872865 0 1 2 4 5 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 414620873505 0 1 2 4 5 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_7 (r7_6 G) (r6_0 G r0_6))
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 70740413149440 2 4 5 11 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_2 G r2_6))
                                        · rcases e53 G with r7_9|b7_9
                                          · rcases e26 G with r2_10|b2_10
                                            · rcases e39 G with r4_9|b4_9
                                              · exact Or.inl (fast9 619892466465 0 1 2 6 7 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_9 (r9_0 G r0_9))
                                              · exact Or.inr (fast10 169759463637025 0 1 7 6 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 96759611352865 0 1 4 5 11 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 95148461719585 0 1 4 5 11 10 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 131942529525025 0 1 6 7 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 150993921275425 0 1 6 8 9 2 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                        · exact Or.inr (fast10 131963752701985 0 1 7 6 8 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_3 G b3_8) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 132302233034785 0 1 6 8 9 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                · rcases e37 G with r4_7|b4_7
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 149053991289345 0 2 5 4 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 653965750785 0 2 6 7 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 131963752701985 0 1 7 6 8 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_3 G b3_8) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 94590615569185 0 1 2 3 11 10 8 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
              · exact Or.inr (fast10 131942277866785 0 1 7 6 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 132376069537825 0 1 7 6 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 129785914493200 1 7 6 4 5 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_1 G b1_8))

theorem b910_326 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (b1_8 : G.blue 1 8) (r2_5 : G.red 2 5) (r3_7 : G.red 3 7) (r0_9 : G.red 0 9) (r2_4 : G.red 2 4) (b3_5 : G.blue 3 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e58 G with r9_10|b9_10
  · rcases e5 G with r0_7|b0_7
    · rcases e51 G with r6_11|b6_11
      · exact Or.inl (fast9 130088523989505 0 2 4 5 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
      · rcases e27 G with r2_11|b2_11
        · rcases e6 G with r0_8|b0_8
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 92978048075265 0 7 6 10 11 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
            · rcases e39 G with r4_9|b4_9
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 619608233505 0 1 6 7 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 589574910465 0 2 3 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 111327971542785 0 4 5 9 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 53366696727585 0 1 11 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 483593106465 0 1 3 2 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 3575835363105 0 1 10 9 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_0 G r0_7))
                              · rcases e25 G with r2_9|b2_9
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 590138790945 0 1 4 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e13 G with r1_5|b1_5
                                    · exact Or.inl (fast9 590141740065 0 1 5 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e17 G with r1_9|b1_9
                                      · exact Or.inl (fast9 246966154785 0 1 9 4 5 2 3 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_8 (r8_0 G r0_8))
                                      · exact Or.inr (fast10 132667837538320 1 7 6 4 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                                · exact Or.inr (fast10 8066092905505 0 1 3 2 9 8 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 129764981112865 0 1 6 7 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 130038785277985 0 1 6 9 8 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 93020996788240 1 7 6 10 11 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8))
          · exact Or.inr (fast10 150676921741345 0 1 7 6 4 5 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · exact Or.inr (fast10 150676635412240 1 7 6 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
    · exact Or.inr (fast10 92374704873505 0 1 8 10 11 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
  · exact Or.inr (fast10 132603413028880 1 7 6 4 5 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))

theorem b910_327 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (b1_8 : G.blue 1 8) (r2_5 : G.red 2 5) (r3_7 : G.red 3 7) (r0_9 : G.red 0 9) (b2_4 : G.blue 2 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e42 G with r5_6|b5_6
  · rcases e58 G with r9_10|b9_10
    · rcases e17 G with r1_9|b1_9
      · rcases e5 G with r0_7|b0_7
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 92567693033505 0 1 9 10 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 92567557408545 0 1 9 10 11 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_0 G r0_7))
            · rcases e6 G with r0_8|b0_8
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 4606627514145 0 1 9 10 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_0 G r0_7))
                · rcases e25 G with r2_9|b2_9
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 620174211105 0 1 4 5 6 7 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_0 G r0_9))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 92567114909985 0 1 9 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 246263857185 0 1 9 3 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_3 G r3_9) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 150841236390945 0 1 9 2 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 150840660748065 0 1 9 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 10103499543585 0 1 9 2 3 7 6 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_0 G r0_10))
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 225895798305 0 1 9 8 3 2 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 129785914497040 1 7 6 4 5 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_1 G b1_8))
                                · exact Or.inr (fast10 95140656071440 1 4 2 3 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 246511859745 0 1 9 5 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_0 G r0_8))
                              · exact Or.inr (fast10 169351433258785 0 1 7 6 4 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 148806272434960 1 4 2 3 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                  · exact Or.inr (fast10 106215133968400 1 7 6 4 5 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
              · exact Or.inr (fast10 150676915451425 0 1 7 6 4 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · exact Or.inr (fast10 92374697535265 0 1 8 10 11 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 132667832296720 1 7 6 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
    · exact Or.inr (fast10 132603407787280 1 7 6 4 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
  · exact Or.inr (fast10 150676634433040 1 7 6 5 4 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))

theorem b910_328 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (b1_8 : G.blue 1 8) (r2_5 : G.red 2 5) (r3_7 : G.red 3 7) (b0_9 : G.blue 0 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · rcases e28 G with r3_4|b3_4
    · rcases e22 G with r2_6|b2_6
      · rcases e46 G with r5_10|b5_10
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 52778575948065 0 1 11 5 4 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 3300552698145 0 1 10 5 4 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
            · rcases e24 G with r2_8|b2_8
              · rcases e3 G with r0_5|b0_5
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 580954117665 0 1 6 7 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 208176245025 0 1 9 5 4 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e58 G with r9_10|b9_10
                      · exact Or.inl (fast9 8285837410560 2 6 7 3 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e29 G with r3_5|b3_5
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 123734558327040 2 6 7 3 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 111639964688640 2 3 7 6 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_2 G r2_8))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 95147290272000 2 3 7 6 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_2 G r2_8))
                                  · rcases e5 G with r0_7|b0_7
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 148473569952000 2 6 7 3 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_2 G r2_8))
                                      · rcases e26 G with r2_10|b2_10
                                        · rcases e11 G with r1_3|b1_3
                                          · exact Or.inl (fast9 444803069985 0 1 3 4 5 9 8 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_0 G r0_7))
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 371787532065 0 1 4 5 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_0 G r0_7))
                                            · rcases e9 G with r0_11|b0_11
                                              · exact Or.inl (fast9 167126899249665 0 2 6 7 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e44 G with r5_8|b5_8
                                                · rcases e49 G with r6_9|b6_9
                                                  · exact Or.inl (fast9 509361795585 0 2 3 4 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                                  · rcases e43 G with r5_7|b5_7
                                                    · rcases e13 G with r1_5|b1_5
                                                      · rcases e48 G with r6_8|b6_8
                                                        · exact Or.inl (fast9 32618337825 0 1 5 4 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                        · rcases e25 G with r2_9|b2_9
                                                          · rcases e55 G with r7_11|b7_11
                                                            · exact Or.inl (fast9 148436489098785 0 1 5 4 3 2 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                            · rcases e10 G with r1_2|b1_2
                                                              · exact Or.inl (fast9 363199955745 0 1 2 8 9 5 4 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_0 G r0_7))
                                                              · exact Or.inr (fast10 97484600787745 0 1 2 3 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                          · exact Or.inr (fast10 130451914131745 0 1 7 6 8 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
                                                      · rcases e54 G with r7_10|b7_10
                                                        · rcases e25 G with r2_9|b2_9
                                                          · rcases e48 G with r6_8|b6_8
                                                            · exact Or.inl (fast9 444937286145 0 2 3 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                            · rcases e52 G with r7_8|b7_8
                                                              · exact Or.inl (fast9 95212718465280 2 3 4 5 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_2 G r2_9))
                                                              · exact Or.inr (fast10 186398983585825 0 1 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                                          · exact Or.inr (fast10 130429654173985 0 1 5 4 6 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
                                                        · exact Or.inr (fast10 184272974774305 0 1 5 4 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 186334308401185 0 1 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                                · exact Or.inr (fast10 76592261312545 0 1 3 11 10 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 146961768412705 0 1 7 6 10 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                    · rcases e10 G with r1_2|b1_2
                                      · rcases e44 G with r5_8|b5_8
                                        · rcases e26 G with r2_10|b2_10
                                          · rcases e49 G with r6_9|b6_9
                                            · exact Or.inl (fast9 516848370465 0 1 2 3 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                            · rcases e4 G with r0_6|b0_6
                                              · exact Or.inl (fast9 19484013345 0 1 2 8 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_0 G r0_6))
                                              · rcases e48 G with r6_8|b6_8
                                                · exact Or.inl (fast9 581272879905 0 1 2 3 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                                · rcases e25 G with r2_9|b2_9
                                                  · rcases e57 G with r8_11|b8_11
                                                    · exact Or.inl (fast9 150664003272960 2 6 7 3 4 5 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_2 G r2_10))
                                                    · rcases e43 G with r5_7|b5_7
                                                      · rcases e9 G with r0_11|b0_11
                                                        · exact Or.inl (fast9 158331092558625 0 1 2 6 7 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                                                        · rcases e13 G with r1_5|b1_5
                                                          · rcases e6 G with r0_8|b0_8
                                                            · exact Or.inl (fast9 40072864545 0 1 2 6 7 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                                                            · rcases e8 G with r0_10|b0_10
                                                              · exact Or.inl (fast9 9897022808865 0 1 2 6 7 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                                                              · rcases e42 G with r5_6|b5_6
                                                                · rcases e32 G with r3_8|b3_8
                                                                  · exact Or.inl (fast9 581239333665 0 1 2 6 7 3 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                                                  · rcases e27 G with r2_11|b2_11
                                                                    · rcases e39 G with r4_9|b4_9
                                                                      · rcases e52 G with r7_8|b7_8
                                                                        · exact Or.inl (fast9 444538897185 0 1 2 3 4 9 8 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_0 G r0_5))
                                                                        · rcases e40 G with r4_10|b4_10
                                                                          · exact Or.inl (fast9 148794856833825 0 1 2 8 9 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                                                          · exact Or.inr (fast10 130469094326305 0 1 7 6 4 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_0 G b0_9))
                                                                      · exact Or.inr (fast10 169768045084705 0 1 7 6 4 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
                                                                    · exact Or.inr (fast10 151342635050785 0 1 7 6 8 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                                                · rcases e41 G with r4_11|b4_11
                                                                  · rcases e37 G with r4_7|b4_7
                                                                    · exact Or.inl (fast9 131942747357985 0 1 2 3 7 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                                                    · exact Or.inr (fast10 186398197153825 0 1 7 4 5 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                                                  · exact Or.inr (fast10 134794131669025 0 1 7 6 5 4 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_0 G b0_10))
                                                          · exact Or.inr (fast10 186397878386785 0 7 6 4 5 1 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                                      · exact Or.inr (fast10 149160829714465 0 1 7 5 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 130451914131745 0 1 7 6 8 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
                                          · exact Or.inr (fast10 97483745158945 0 1 7 6 11 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 167843905994785 0 1 7 6 4 5 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 97202240242465 0 1 2 3 11 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 132668368905505 0 1 6 7 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 132667300667425 0 1 6 4 5 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 132667295425825 0 1 6 4 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 132668656386145 0 5 4 6 7 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e50 G with r6_10|b6_10
                · rcases e39 G with r4_9|b4_9
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 132237905568000 2 3 4 9 8 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                    · exact Or.inr (fast10 169351153223440 1 7 6 4 5 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 169694745364240 1 7 6 4 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 111777396324385 0 1 7 6 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e24 G with r2_8|b2_8
          · rcases e33 G with r3_9|b3_9
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 111639964688640 2 3 7 6 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_2 G r2_8))
              · rcases e10 G with r1_2|b1_2
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 158331092558625 0 1 2 6 7 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 185969240637505 0 9 8 1 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_1 G b1_8) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e5 G with r0_7|b0_7
                  · rcases e52 G with r7_8|b7_8
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 517818500385 0 1 4 3 2 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 53294374348065 0 1 11 5 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 151067965796865 0 2 3 7 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 70957999223040 2 6 7 11 5 4 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_2 G r2_8))
                            · exact Or.inr (fast10 98957784531745 0 1 2 3 11 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 95286114403105 0 1 2 3 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 94560843219745 0 1 2 3 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 149122143588385 0 1 7 6 4 5 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 129785914493200 1 7 6 4 5 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_1 G b1_8))
      · exact Or.inr (fast10 132668117247265 0 1 7 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 132668117573665 0 1 7 6 4 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 132668123840545 0 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_329 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (b1_8 : G.blue 1 8) (r2_5 : G.red 2 5) (b3_7 : G.blue 3 7) (r0_5 : G.red 0 5) (r9_10 : G.red 9 10) (r2_11 : G.red 2 11) (r0_4 : G.red 0 4) (r5_11 : G.red 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e32 G with r3_8|b3_8
  · exact Or.inl (fast9 130103158321665 0 2 3 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
  · rcases e14 G with r1_6|b1_6
    · rcases e52 G with r7_8|b7_8
      · exact Or.inl (fast9 141172411468065 0 1 6 7 8 9 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 130103209101345 0 1 6 8 9 10 11 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_0 G r0_5))
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 130087102973985 0 1 6 7 9 10 11 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_0 G r0_5))
          · rcases e25 G with r2_9|b2_9
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 5911008053025 0 1 6 7 10 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_0 G r0_4))
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 130086028772385 0 1 6 2 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · rcases e44 G with r5_8|b5_8
                  · rcases e8 G with r0_10|b0_10
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 88443099612705 0 1 6 7 11 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 151046539183905 0 1 6 7 5 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 57610452148480 2 3 11 10 8 9 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_2 G b2_6))
                    · exact Or.inr (fast10 169622049425185 0 1 7 9 8 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 57618505212160 2 3 11 10 7 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_2 G b2_6))
            · rcases e40 G with r4_10|b4_10
              · rcases e29 G with r3_5|b3_5
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 5498689980705 0 1 6 7 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 74320121586945 0 4 10 11 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 130451914131745 0 1 7 6 8 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 57901905813760 2 3 11 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
                · rcases e6 G with r0_8|b0_8
                  · rcases e18 G with r1_10|b1_10
                    · rcases e41 G with r4_11|b4_11
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 129743505917985 0 1 6 7 4 10 11 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_0 G r0_5))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 92947428540465 0 6 1 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_1 G r1_6) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 589389129505 0 1 7 4 5 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                      · exact Or.inr (fast10 95277813080320 2 3 5 4 11 10 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_2 G b2_9))
                    · exact Or.inr (fast10 11584119531280 1 7 6 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_1 G b1_10))
                  · exact Or.inr (fast10 662304028705 0 1 7 6 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 111712686864400 1 7 6 4 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
    · rcases e39 G with r4_9|b4_9
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 113799459320865 0 1 3 2 5 11 10 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_0 G r0_4))
        · rcases e44 G with r5_8|b5_8
          · rcases e30 G with r3_6|b3_6
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 508225401345 0 2 3 6 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 7079525364225 0 2 3 6 7 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                · rcases e7 G with r0_9|b0_9
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 225893840385 0 4 9 8 5 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 654252061185 0 2 3 6 7 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 106173008720385 0 2 3 6 7 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 130103153068065 0 1 5 8 9 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 130086045561345 0 2 3 6 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_9 r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 167570920701985 0 1 5 4 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                        · exact Or.inr (fast10 92374697535265 0 1 8 10 11 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e40 G with r4_10|b4_10
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 148794850543905 0 1 5 8 9 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 113251116921345 0 2 3 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 123872849723425 0 1 5 4 6 7 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 76594417119265 0 1 3 11 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e13 G with r1_5|b1_5
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 111325556082465 0 1 5 9 10 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 (r4_0 G r0_4))
                · rcases e9 G with r0_11|b0_11
                  · rcases e34 G with r3_10|b3_10
                    · exact Or.inl (fast9 165270344988705 0 1 5 4 9 10 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_3 G r3_10) (r3_2 G) r2_11 (r11_0 G r0_11))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 76311237230625 0 1 5 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 111328105596705 0 1 5 9 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 130088523005985 0 1 5 4 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · rcases e7 G with r0_9|b0_9
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 113475591471105 0 4 9 8 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                · rcases e1 G with r0_3|b0_3
                                  · exact Or.inl (fast9 130085972908065 0 1 5 4 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 130103153068065 0 1 5 8 9 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 57520759898625 0 2 11 10 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 92371970205985 0 1 8 10 11 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 132668150793505 0 1 7 3 2 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 130103153068065 0 1 5 8 9 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_0 G r0_4))
                        · exact Or.inr (fast10 92374697535265 0 1 8 10 11 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 148847799044385 0 1 5 6 7 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                      · exact Or.inr (fast10 185852702912545 0 1 7 6 5 4 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186334555942945 0 1 3 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e53 G with r7_9|b7_9
                · rcases e23 G with r2_7|b2_7
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74247106528545 0 1 10 11 2 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 5940821164545 0 2 7 6 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 95041338082305 0 4 5 2 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 163097096958465 0 2 3 10 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 158764347359745 0 2 7 6 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 167632579080705 0 2 3 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e49 G with r6_9|b6_9
                                    · exact Or.inl (fast9 158699922850305 0 2 7 6 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 113902703890465 0 1 5 4 3 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                            · exact Or.inr (fast10 129766434045985 0 1 5 4 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 185853522767905 0 1 5 4 6 7 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 150677454288400 1 5 4 6 7 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                · exact Or.inr (fast10 57610420690960 1 3 11 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
          · rcases e5 G with r0_7|b0_7
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 76311237231105 0 2 5 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
              · rcases e10 G with r1_2|b1_2
                · rcases e8 G with r0_10|b0_10
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 92567685461505 0 4 9 10 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 r4_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 95075816178465 0 1 2 5 11 10 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 7080660763425 0 1 2 5 4 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 150976698139425 0 1 2 3 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 150993877992225 0 1 2 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 151075479159585 0 1 2 5 4 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 126718721759265 0 1 10 9 4 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 169351153223440 1 7 6 4 5 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                                  · exact Or.inr (fast10 167156711268385 0 1 7 6 4 5 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                · exact Or.inr (fast10 185852990205985 0 1 3 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 111328105727745 0 4 5 9 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_2 G r2_11) r2_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 113293244519440 1 7 6 2 3 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_1 G b1_8))
                          · exact Or.inr (fast10 113293781389345 0 1 6 7 3 11 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 169355734515745 0 1 7 6 4 5 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 75894915346960 1 2 3 11 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
            · exact Or.inr (fast10 75894915346465 0 1 3 11 10 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e10 G with r1_2|b1_2
        · rcases e1 G with r0_3|b0_3
          · rcases e8 G with r0_10|b0_10
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 95073400849185 0 1 2 5 11 10 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
              · rcases e23 G with r2_7|b2_7
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 507972748065 0 1 2 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 151067965784865 0 1 2 7 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 151046574834465 0 1 2 7 6 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e13 G with r1_5|b1_5
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 113800620540705 0 1 2 7 6 11 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 113838113432385 0 3 2 1 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 130103158309665 0 1 2 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 3575397783585 0 1 10 9 5 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e30 G with r3_6|b3_6
                                      · exact Or.inl (fast9 8248041161505 0 1 2 3 6 7 10 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_0 G r0_5))
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 6942550628385 0 1 4 5 9 10 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_7 G r7_10) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 150677741596705 0 1 4 5 6 7 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 93021315530785 0 1 7 10 11 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 74330432622625 0 1 10 11 3 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 130041310838800 1 5 4 9 8 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_1 G b1_6))
                · rcases e42 G with r5_6|b5_6
                  · rcases e13 G with r1_5|b1_5
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 10477123928865 0 1 2 5 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 76308827603745 0 1 2 11 10 9 8 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) (r5_0 G r0_5))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 113838113432385 0 3 2 1 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e18 G with r1_10|b1_10
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 132310767305505 0 1 2 5 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 132302179468065 0 1 2 8 9 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                  · rcases e30 G with r3_6|b3_6
                                    · exact Or.inl (fast9 131941486117665 0 1 2 3 6 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                    · rcases e46 G with r5_10|b5_10
                                      · rcases e43 G with r5_7|b5_7
                                        · rcases e55 G with r7_11|b7_11
                                          · exact Or.inl (fast9 131943094616865 0 1 2 5 6 7 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                          · rcases e7 G with r0_9|b0_9
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 76486932824865 0 1 2 11 10 4 5 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 r7_9 (r9_0 G r0_9))
                                              · rcases e49 G with r6_9|b6_9
                                                · exact Or.inl (fast9 76484919558945 0 1 2 11 10 4 5 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 r6_9 (r9_0 G r0_9))
                                                · rcases e29 G with r3_5|b3_5
                                                  · rcases e44 G with r5_8|b5_8
                                                    · exact Or.inl (fast9 9302905013025 0 1 2 3 5 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                                    · exact Or.inr (fast10 57748677402880 2 3 11 10 8 5 4 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
                                                  · exact Or.inr (fast10 663628310305 0 1 6 4 5 3 2 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 132668905768225 0 1 6 3 2 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 663093789985 0 1 6 3 2 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 95219483164705 0 1 6 3 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 73712242611745 0 1 10 11 3 2 7 6 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 131985469695265 0 1 6 7 2 3 11 10 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 150677454288400 1 5 4 6 7 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                  · exact Or.inr (fast10 57611240546560 2 3 11 10 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (fast10 169768045084705 0 1 7 6 4 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 167569021837345 0 1 7 6 4 9 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
        · exact Or.inr (fast10 76375944344080 1 2 3 11 10 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_1 G b1_7))

theorem b910_330 (_r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (b1_8 : G.blue 1 8) (r2_5 : G.red 2 5) (b3_7 : G.blue 3 7) (r0_5 : G.red 0 5) (r9_10 : G.red 9 10) (r2_11 : G.red 2 11) (r0_4 : G.red 0 4) (b5_11 : G.blue 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e1 G with r0_3|b0_3
  · rcases e10 G with r1_2|b1_2
    · rcases e32 G with r3_8|b3_8
      · exact Or.inl (fast9 111338446202625 0 3 8 9 10 11 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_4 G) (r4_0 G r0_4))
      · rcases e8 G with r0_10|b0_10
        · rcases e38 G with r4_8|b4_8
          · exact Or.inl (fast9 76308693910305 0 1 2 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
          · rcases e22 G with r2_6|b2_6
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 508224406305 0 1 2 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 150909417031425 0 4 5 9 7 6 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) r2_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e4 G with r0_6|b0_6
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 130088272134945 0 1 2 5 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 95073550337025 0 4 5 2 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 10446777484065 0 1 2 6 7 4 5 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 r9_10 (r10_0 G r0_10))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 109148012873505 0 1 10 9 8 11 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_2 G r2_11) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 95039045317665 0 1 3 2 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                              · rcases e6 G with r0_8|b0_8
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 74255697315105 0 1 10 11 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 113286898262800 1 3 2 4 5 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                                · exact Or.inr (fast10 150677208051745 0 1 3 7 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                        · rcases e6 G with r0_8|b0_8
                          · rcases e20 G with r2_4|b2_4
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 8111202239265 0 1 2 4 5 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 r9_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 113838111597825 0 3 5 4 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 169540704436240 1 8 9 7 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_1 G b1_10))
                            · exact Or.inr (fast10 169342566618640 1 7 6 8 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                          · exact Or.inr (fast10 73712499331105 0 1 10 11 5 4 6 7 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 130039706877985 0 1 7 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
            · rcases e17 G with r1_9|b1_9
              · rcases e5 G with r0_7|b0_7
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 76311234085665 0 1 2 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 76278627078945 0 1 2 11 10 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                    · exact Or.inr (fast10 150676637635600 1 7 6 2 3 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                · exact Or.inr (fast10 105568842053665 0 1 8 4 5 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 106279560827920 1 7 6 2 3 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
        · exact Or.inr (fast10 169339127283745 0 1 8 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 150677208052240 1 2 3 7 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
  · exact Or.inr (fast10 92374418563105 0 1 8 10 11 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))

theorem b910_331 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (b1_8 : G.blue 1 8) (r2_5 : G.red 2 5) (b3_7 : G.blue 3 7) (r0_5 : G.red 0 5) (r9_10 : G.red 9 10) (b2_11 : G.blue 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e33 G with r3_9|b3_9
    · rcases e13 G with r1_5|b1_5
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 57518211032865 0 1 11 10 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
        · rcases e44 G with r5_8|b5_8
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 148846390367265 0 1 5 2 3 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
            · rcases e42 G with r5_6|b5_6
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 111327575028225 0 2 3 9 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 95039106615585 0 1 5 6 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · rcases e8 G with r0_10|b0_10
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 151075477804065 0 1 5 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 7079518570785 0 1 5 6 7 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 371389907745 0 1 2 3 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 345902629665 0 1 2 3 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 10476589155105 0 1 2 7 6 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                  · rcases e47 G with r5_11|b5_11
                                    · exact Or.inl (fast9 151002467549985 0 1 2 3 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e1 G with r0_3|b0_3
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 10475431863105 0 3 2 1 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                        · rcases e7 G with r0_9|b0_9
                                          · rcases e25 G with r2_9|b2_9
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 345334432545 0 1 2 3 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                              · rcases e34 G with r3_10|b3_10
                                                · exact Or.inl (fast9 5939948765985 0 1 2 3 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 76529878066960 1 4 5 11 10 3 2 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_1 G b1_8))
                                            · exact Or.inr (fast10 71031866947600 1 4 5 11 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
                                          · exact Or.inr (fast10 88688931599905 0 1 4 5 11 2 3 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 140751538661665 0 1 8 7 6 4 5 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                              · rcases e29 G with r3_5|b3_5
                                · rcases e20 G with r2_4|b2_4
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 151139904406305 0 1 2 3 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 151002467549985 0 1 2 3 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e53 G with r7_9|b7_9
                                        · exact Or.inl (fast9 10447345435425 0 1 2 3 5 6 7 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_6 (r6_7 G) r7_9 r9_10 (r10_0 G r0_10))
                                        · exact Or.inr (fast10 130039706877985 0 1 7 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                                  · exact Or.inr (fast10 92374445754145 0 1 8 10 11 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 92359958820385 0 1 7 10 11 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e47 G with r5_11|b5_11
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 76278622816545 0 1 5 11 10 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 150909421105665 0 2 3 9 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 186334555943440 1 2 3 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                              · exact Or.inr (fast10 150677208052240 1 2 3 7 6 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                            · exact Or.inr (fast10 186334019203600 1 2 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e24 G with r2_8|b2_8
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 344730461985 0 1 6 7 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 413729912865 0 1 5 6 7 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 443794102305 0 1 5 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                              · exact Or.inr (fast10 92373590255905 0 1 8 10 11 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 169339404178465 0 1 8 2 3 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 515466945825 0 1 5 6 2 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_2 G r2_6) (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                          · exact Or.inr (fast10 169339370371105 0 1 8 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169614029907745 0 1 8 9 7 3 2 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e5 G with r0_7|b0_7
                · rcases e20 G with r2_4|b2_4
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 130105702613025 0 1 5 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 151075477804065 0 1 5 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 148848808035105 0 1 2 4 5 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 414872531745 0 1 2 4 5 9 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_3 G r3_9) r3_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 376218600225 0 1 2 3 9 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 10475431744545 0 1 4 2 3 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 150676635412240 1 7 6 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                                · exact Or.inr (fast10 150677455267600 1 4 5 6 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                          · exact Or.inr (fast10 150677207069200 1 2 3 7 6 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 483589907745 0 1 5 4 2 3 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 169614248015905 0 1 8 9 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 150676634433040 1 7 6 5 4 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                · rcases e25 G with r2_9|b2_9
                  · rcases e28 G with r3_4|b3_4
                    · rcases e32 G with r3_8|b3_8
                      · rcases e9 G with r0_11|b0_11
                        · exact Or.inl (fast9 167632576730145 0 1 5 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 3603486565665 0 1 10 9 2 3 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 9302902593825 0 1 5 4 3 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_0 G r0_2))
                            · exact Or.inr (fast10 179222132380705 0 1 10 2 3 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 105568845382945 0 1 8 3 2 11 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 92374697539105 0 1 8 10 11 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 123435901019425 0 1 8 9 2 3 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e9 G with r0_11|b0_11
            · rcases e10 G with r1_2|b1_2
              · exact Or.inl (fast9 167606807061825 0 4 5 1 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 185852990206480 1 2 3 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_1 G b1_11))
            · exact Or.inr (fast10 175936729614625 0 1 8 5 4 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 150677454284560 1 5 4 6 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
    · rcases e47 G with r5_11|b5_11
      · rcases e4 G with r0_6|b0_6
        · rcases e40 G with r4_10|b4_10
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 5942241657345 0 2 5 4 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
            · rcases e29 G with r3_5|b3_5
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 132302179480065 0 2 3 8 9 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                · rcases e12 G with r1_4|b1_4
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 95073400457505 0 1 4 5 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 95073551450145 0 1 4 5 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 130088272330785 0 1 4 5 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 4767421270305 0 1 4 10 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 95041339195425 0 1 4 5 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 186059148632320 2 3 9 7 6 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_2 G b2_11))
                              · exact Or.inr (fast10 169355734485025 0 1 7 6 4 5 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_2 G b2_8) b2_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 129785914497040 1 7 6 4 5 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_1 G b1_8))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 129744675090945 0 2 3 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e10 G with r1_2|b1_2
                        · exact Or.inl (fast9 8284997567265 0 1 2 3 5 4 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                        · exact Or.inr (fast10 130041023967760 1 2 3 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_1 G b1_4))
                    · exact Or.inr (fast10 150677452187425 0 1 4 6 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
              · exact Or.inr (fast10 150676635412240 1 7 6 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
          · exact Or.inr (fast10 111712686868240 1 7 6 4 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
        · rcases e46 G with r5_10|b5_10
          · rcases e17 G with r1_9|b1_9
            · rcases e40 G with r4_10|b4_10
              · rcases e29 G with r3_5|b3_5
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 9019439273505 0 1 9 8 3 2 5 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 r5_10 (r10_4 G r4_10) (r4_0 G r0_4))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 6820415768865 0 1 9 8 4 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e9 G with r0_11|b0_11
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 9019439277345 0 1 9 8 2 3 5 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_5 r5_10 (r10_4 G r4_10) (r4_0 G r0_4))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 167333909778465 0 1 9 5 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 167333909759265 0 1 9 5 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_2 G r2_5) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 7921624154145 0 1 9 8 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 5704798079265 0 1 9 7 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 130039697938465 0 1 7 9 8 10 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 132231741855265 0 1 8 9 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 176429539363105 0 1 7 6 4 8 9 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 74182843524385 0 1 10 11 2 3 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_0 G b0_6))
                · exact Or.inr (fast10 92372038415905 0 1 8 10 11 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 132229326525985 0 1 8 9 3 2 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_0 G b0_6))
            · exact Or.inr (fast10 111276596430625 0 1 9 8 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 113250679735585 0 1 7 3 2 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
      · exact Or.inr (fast10 106215133972240 1 7 6 4 5 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
  · exact Or.inr (fast10 92374160799265 0 1 8 10 11 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
end WildCycles.Offset
