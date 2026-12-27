import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_249 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (b2_8 : G.blue 2 8) (r1_7 : G.red 1 7) (r5_10 : G.red 5 10) (r7_10 : G.red 7 10) (b3_9 : G.blue 3 9) (r6_10 : G.red 6 10) (b4_9 : G.blue 4 9) (b3_4 : G.blue 3 4) (r7_11 : G.red 7 11) (b3_8 : G.blue 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e47 G with r5_11|b5_11
  · rcases e25 G with r2_9|b2_9
    · rcases e29 G with r3_5|b3_5
      · exact Or.inl (fast9 111051554195745 0 1 7 6 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
      · rcases e5 G with r0_7|b0_7
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (fast9 111051554687265 0 1 7 6 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 4978678040865 0 1 7 10 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 8068498732065 0 1 3 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
              · rcases e4 G with r0_6|b0_6
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 4832794543905 0 1 7 10 8 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 (r6_0 G r0_6))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 6078257432865 0 1 7 6 10 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 95138630076705 0 1 7 5 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 78719606718465 0 4 5 11 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 727837914145 0 1 3 2 4 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 225644799265 0 1 9 8 2 3 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 95138630076705 0 1 7 5 11 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · exact Or.inr (fast10 436384248865 0 1 3 2 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 226181539105 0 1 9 8 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
    · rcases e30 G with r3_6|b3_6
      · rcases e20 G with r2_4|b2_4
        · exact Or.inl (fast9 111051554687265 0 1 7 6 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 91261197388065 0 1 10 5 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 148461258289665 0 2 3 6 7 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
            · exact Or.inr (fast10 169476272588560 1 9 8 7 6 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
      · rcases e40 G with r4_10|b4_10
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 5498438322465 0 1 7 6 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e51 G with r6_11|b6_11
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 96311225352225 0 1 7 6 11 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
              · rcases e52 G with r7_8|b7_8
                · rcases e18 G with r1_10|b1_10
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 111051554687265 0 1 7 6 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 8066830958625 0 1 7 6 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 108853535738145 0 1 10 4 5 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 96757902412065 0 1 7 6 11 5 4 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_0 G r0_2))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 60500328579105 0 1 11 6 7 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_8 r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 57861958296865 0 1 11 10 2 3 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_9 (b9_0 G b0_9))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e23 G with r2_7|b2_7
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 7698034209825 0 1 3 2 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 146742734487585 0 1 7 6 10 8 9 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_5 G r5_11) (r5_0 G r0_5))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 148452211556385 0 1 7 8 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                              · exact Or.inr (fast10 74247268029985 0 1 10 11 3 2 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 74384547599905 0 1 10 11 3 2 8 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 74356487706145 0 1 10 11 3 2 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 74393135183905 0 1 10 11 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e14 G with r1_6|b1_6
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 96758154070305 0 1 6 7 11 5 4 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_0 G r0_2))
                    · exact Or.inr (fast10 169476279927040 2 9 8 7 6 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_2 G b2_10))
                  · exact Or.inr (fast10 709802685985 0 1 6 7 8 2 3 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_9 (b9_0 G b0_9))
            · rcases e8 G with r0_10|b0_10
              · rcases e2 G with r0_4|b0_4
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 8066830958625 0 1 7 6 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 7698034209345 0 2 3 1 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 78718971543585 0 1 7 11 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e19 G with r1_11|b1_11
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 108853535738145 0 1 10 4 5 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 59374794377505 0 1 11 7 6 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                              · exact Or.inr (fast10 727014848545 0 1 3 7 6 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 53502481365025 0 1 11 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 74393212844065 0 1 10 11 6 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 78066136549665 0 1 7 11 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 148657559725345 0 1 9 8 2 3 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_0 G b0_4))
              · exact Or.inr (fast10 169531090097185 0 1 9 2 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e5 G with r0_7|b0_7
          · rcases e14 G with r1_6|b1_6
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 111051806345505 0 1 6 7 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e52 G with r7_8|b7_8
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 6619676051745 0 1 6 7 8 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e9 G with r0_11|b0_11
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 167148374065185 0 1 6 7 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 167560690532385 0 1 6 7 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 148732092874785 0 1 6 9 8 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 5499542276385 0 1 4 5 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 166396755443745 0 1 6 7 9 8 10 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_5 G r5_10) r5_11 (r11_0 G r0_11))
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 167126898857505 0 1 6 7 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 93022668939520 2 5 4 10 11 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
                                  · exact Or.inr (fast10 169670120538145 0 1 4 5 9 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e4 G with r0_6|b0_6
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 129764979965985 0 1 6 7 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 129764979378465 0 1 6 7 8 10 11 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 93022417281280 2 5 4 10 11 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
                              · exact Or.inr (fast10 234516481825 0 1 9 5 4 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 186040811283745 0 1 9 8 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e2 G with r0_4|b0_4
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 7698284884545 0 2 3 1 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 96311477010465 0 1 6 7 11 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 76594417119265 0 1 3 11 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 150857874829345 0 1 9 8 7 6 3 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
            · rcases e7 G with r0_9|b0_9
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 113903410348065 0 1 7 6 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                · exact Or.inr (fast10 111776560871440 1 6 5 4 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (fast10 111776574502945 0 1 6 4 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 113458691986465 0 1 9 2 3 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
  · rcases e31 G with r3_7|b3_7
    · rcases e4 G with r0_6|b0_6
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 9239289414945 0 1 7 3 2 9 8 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_0 G r0_5))
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (fast9 8797057074465 0 1 7 3 2 4 5 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_0 G r0_6))
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 6628302139905 0 2 3 7 6 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
            · rcases e8 G with r0_10|b0_10
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 7178057429505 0 2 3 7 6 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e5 G with r0_7|b0_7
                  · rcases e14 G with r1_6|b1_6
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 129743539679745 0 2 3 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 5499542276385 0 1 4 5 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 6895351925025 0 1 6 9 8 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e7 G with r0_9|b0_9
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 8350540518945 0 1 6 7 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 8350547116065 0 1 6 7 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 169614256840960 2 3 8 9 6 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e40 G with r4_10|b4_10
                                · exact Or.inl (fast9 7697748996705 0 2 3 7 6 1 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 92360647145505 0 1 6 10 11 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_0 G r0_5))
                                  · exact Or.inr (fast10 93084832728865 0 1 4 10 11 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 74384548582945 0 1 10 11 3 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_0 G b0_9))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 8350496797185 0 2 3 7 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 106279810136080 1 6 7 4 5 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                      · exact Or.inr (fast10 106279021606945 0 1 6 4 5 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 105762117932065 0 1 9 2 3 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 169556727780385 0 1 9 2 3 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 123368817386785 0 1 9 8 2 3 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
    · rcases e19 G with r1_11|b1_11
      · rcases e4 G with r0_6|b0_6
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 59954606115105 0 1 11 7 6 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
          · rcases e26 G with r2_10|b2_10
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 59374794999585 0 1 11 7 6 10 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_5 (r5_0 G r0_5))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 59374795491105 0 1 11 7 6 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_2 G r2_10) r2_4 (r4_5 G) (r5_0 G r0_5))
                · rcases e8 G with r0_10|b0_10
                  · rcases e58 G with r9_10|b9_10
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 5940822147105 0 1 7 6 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 61573818246945 0 1 11 7 6 3 2 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_0 G r0_5))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e6 G with r0_8|b0_8
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 78654548017185 0 1 7 11 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                              · rcases e14 G with r1_6|b1_6
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 8286122606625 0 1 6 7 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 73668731863665 0 2 10 11 7 6 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6) r1_4 (r4_5 G) (r5_0 G r0_5))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 8286686425665 0 2 3 1 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 62080614926625 0 1 11 7 6 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                        · rcases e18 G with r1_10|b1_10
                                          · rcases e9 G with r0_11|b0_11
                                            · rcases e34 G with r3_10|b3_10
                                              · rcases e2 G with r0_4|b0_4
                                                · rcases e45 G with r5_9|b5_9
                                                  · exact Or.inl (fast9 6005497331745 0 1 6 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                                  · rcases e44 G with r5_8|b5_8
                                                    · exact Or.inl (fast9 5941072822305 0 1 6 7 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                                    · rcases e40 G with r4_10|b4_10
                                                      · rcases e49 G with r6_9|b6_9
                                                        · exact Or.inl (fast9 8066821032225 0 1 7 6 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                                        · rcases e1 G with r0_3|b0_3
                                                          · rcases e21 G with r2_5|b2_5
                                                            · exact Or.inl (fast9 5498691217185 0 1 6 7 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                                            · rcases e7 G with r0_9|b0_9
                                                              · rcases e42 G with r5_6|b5_6
                                                                · exact Or.inl (fast9 7697459484705 0 1 7 6 5 4 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                                                                · rcases e22 G with r2_6|b2_6
                                                                  · exact Or.inl (fast9 7697463797025 0 1 7 6 2 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                                                  · rcases e10 G with r1_2|b1_2
                                                                    · exact Or.inl (fast9 113251116909105 0 2 1 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                                                    · exact Or.inr (fast10 71096612565520 1 2 3 11 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                                                              · exact Or.inr (fast10 727868388385 0 1 3 2 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                                          · exact Or.inr (fast10 242250787105 0 1 9 5 4 7 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                                      · exact Or.inr (fast10 76594168602880 2 3 5 11 10 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9))
                                                · exact Or.inr (fast10 140962531274785 0 1 9 8 6 7 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 74395147444240 1 3 10 11 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9))
                                            · exact Or.inr (fast10 175945324966945 0 1 3 2 8 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_0 G b0_11))
                                          · exact Or.inr (fast10 169343673901840 1 3 2 8 6 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                                · rcases e9 G with r0_11|b0_11
                                  · rcases e18 G with r1_10|b1_10
                                    · rcases e34 G with r3_10|b3_10
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 60474219923745 0 1 11 7 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 106279810136080 1 6 7 4 5 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                                      · exact Or.inr (fast10 95283887437840 1 6 4 5 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                                    · exact Or.inr (fast10 169758624789520 1 6 3 2 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                                  · exact Or.inr (fast10 176428726895905 0 1 6 3 2 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_0 G b0_11))
                            · rcases e18 G with r1_10|b1_10
                              · rcases e34 G with r3_10|b3_10
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 95138954084385 0 1 6 7 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 251092371745 0 1 9 5 4 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
                                  · exact Or.inr (fast10 106214597097505 0 1 6 4 5 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 129991489180705 0 1 9 2 3 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 74328710797345 0 1 10 11 3 5 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 105762117932065 0 1 9 2 3 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 132603699339520 2 3 7 6 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                  · exact Or.inr (fast10 169532400812065 0 1 9 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169540990746880 2 8 9 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
        · exact Or.inr (fast10 123368817386785 0 1 9 8 2 3 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
      · exact Or.inr (fast10 176073922335760 1 9 8 2 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_1 G b1_11))

theorem b910_250 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (b2_8 : G.blue 2 8) (r1_7 : G.red 1 7) (r5_10 : G.red 5 10) (r7_10 : G.red 7 10) (b3_9 : G.blue 3 9) (r6_10 : G.red 6 10) (_b4_9 : G.blue 4 9) (b3_4 : G.blue 3 4) (b7_11 : G.blue 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e44 G with r5_8|b5_8
    · rcases e13 G with r1_5|b1_5
      · rcases e30 G with r3_6|b3_6
        · exact Or.inl (fast9 5516469242145 0 1 5 8 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
        · rcases e9 G with r0_11|b0_11
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 167488527532065 0 1 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 167488275873825 0 1 5 8 9 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 5524207733025 0 1 7 6 10 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · rcases e26 G with r2_10|b2_10
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 5516720900385 0 1 5 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 5532799759905 0 1 7 6 10 2 3 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) (r2_3 G) r3_8 (r8_5 G r5_8) (r5_0 G r0_5))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 6013836068385 0 1 7 6 10 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 5940821164065 0 1 7 6 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 132604518211840 2 3 5 4 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                      · exact Or.inr (fast10 169533219684385 0 1 9 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169541809619200 2 8 9 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_8 (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10))
          · exact Or.inr (fast10 176147749365025 0 1 9 8 2 3 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_0 G b0_11))
      · exact Or.inr (fast10 106280377350160 1 5 4 6 7 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
    · rcases e10 G with r1_2|b1_2
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 7698033222465 0 3 2 1 7 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) (r2_1 G r1_2) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
        · exact Or.inr (fast10 158555283300385 0 1 9 8 5 4 6 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_0 G b0_3))
      · exact Or.inr (fast10 71096045351440 1 2 3 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
  · exact Or.inr (fast10 123370939770145 0 1 9 8 2 3 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))

theorem b910_251 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (b2_8 : G.blue 2 8) (r1_7 : G.red 1 7) (r5_10 : G.red 5 10) (r7_10 : G.red 7 10) (b3_9 : G.blue 3 9) (b6_10 : G.blue 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e13 G with r1_5|b1_5
    · rcases e49 G with r6_9|b6_9
      · exact Or.inl (fast9 8066829975585 0 1 7 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
      · rcases e9 G with r0_11|b0_11
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 167127184061025 0 2 3 6 7 1 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_5 r5_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 167569494507585 0 4 5 1 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_1 G r1_5) r1_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e29 G with r3_5|b3_5
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 167568152216865 0 1 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 167127651005025 0 2 3 5 4 1 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e6 G with r0_8|b0_8
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 7178303373345 0 1 5 6 7 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 165507977183265 0 1 5 6 7 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) r9_11 (r11_0 G r0_11))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 167127466127985 0 2 3 5 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 169695282104080 1 4 6 7 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 111712166705185 0 1 4 6 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 111776594294800 1 4 5 6 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
              · rcases e41 G with r4_11|b4_11
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 164949099282465 0 1 7 6 8 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                  · rcases e55 G with r7_11|b7_11
                    · rcases e6 G with r0_8|b0_8
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 166397773873185 0 1 5 4 9 8 10 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_7 G r7_10) r7_11 (r11_0 G r0_11))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 88550954764065 0 1 5 4 11 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_2 G r2_7) r2_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 88001198982945 0 1 5 4 11 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_0 G r0_8))
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 8836630205985 0 1 5 4 3 2 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 r7_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 131980860982305 0 1 7 2 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 95221692186880 2 5 4 3 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
                          · exact Or.inr (fast10 93020996788480 2 7 6 10 11 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8))
                      · exact Or.inr (fast10 250273499425 0 1 9 7 6 4 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 130406031827200 2 3 5 4 6 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_2 G b2_8))
                · exact Or.inr (fast10 95221693292800 2 3 5 4 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
        · rcases e21 G with r2_5|b2_5
          · rcases e31 G with r3_7|b3_7
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 92360959625505 0 1 5 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e52 G with r7_8|b7_8
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 581434954785 0 1 5 2 3 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 148435684119585 0 1 5 2 3 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57175955826465 0 1 11 10 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 9167348708385 0 1 3 2 9 8 7 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_5 G r5_10) (r5_0 G r0_5))
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 6005447012385 0 1 3 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 6629438272545 0 1 3 2 5 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 53283541042465 0 1 11 3 2 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 186251391480865 0 1 3 2 8 9 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 176145357628705 0 1 9 8 2 3 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_0 G b0_11))
                · exact Or.inr (fast10 186051406611745 0 1 9 3 2 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186042816685345 0 1 9 8 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186023764509985 0 1 9 3 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 111776593311760 1 5 4 6 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
  · exact Or.inr (fast10 132164885308705 0 1 9 8 2 3 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_0 G b0_4))

theorem b910_252 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (b2_8 : G.blue 2 8) (_r1_7 : G.red 1 7) (b5_10 : G.blue 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e53 G with r7_9|b7_9
  · rcases e14 G with r1_6|b1_6
    · rcases e2 G with r0_4|b0_4
      · rcases e41 G with r4_11|b4_11
        · exact Or.inl (fast9 148804561600545 0 1 6 7 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
        · rcases e8 G with r0_10|b0_10
          · rcases e47 G with r5_11|b5_11
            · exact Or.inl (fast9 148804570447905 0 1 6 7 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
            · rcases e31 G with r3_7|b3_7
              · rcases e27 G with r2_11|b2_11
                · exact Or.inl (fast9 148804561013025 0 1 6 7 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 8067082616865 0 1 6 7 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e4 G with r0_6|b0_6
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 57610275424545 0 1 11 10 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 443783135265 0 1 6 3 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 10412661687585 0 1 6 3 2 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 185969240638480 1 9 8 2 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_2 G b2_8) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                          · exact Or.inr (fast10 185967898481680 1 9 8 2 3 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 123368817386785 0 1 9 8 2 3 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 123371476509985 0 1 9 8 2 3 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e19 G with r1_11|b1_11
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 150909417029745 0 4 5 9 7 6 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_1 G r1_6) r1_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 113912003764480 2 3 7 6 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_2 G b2_8))
                · exact Or.inr (fast10 176073922335760 1 9 8 2 3 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_1 G b1_11))
          · exact Or.inr (fast10 134363766875425 0 1 9 8 2 3 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_0 G b0_10))
      · exact Or.inr (fast10 132164743750945 0 1 9 8 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 111776561854480 1 6 4 5 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
  · exact Or.inr (fast10 57838300176640 2 3 11 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))

theorem b910_253 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (r0_5 : G.red 0 5) (b2_8 : G.blue 2 8) (b1_7 : G.blue 1 7) (r5_11 : G.red 5 11) (r4_10 : G.red 4 10) (r7_10 : G.red 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e33 G with r3_9|b3_9
  · rcases e49 G with r6_9|b6_9
    · exact Or.inl (fast9 7973163774465 0 2 3 9 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
    · rcases e13 G with r1_5|b1_5
      · exact Or.inl (fast9 6004367722785 0 1 5 4 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
      · rcases e9 G with r0_11|b0_11
        · exact Or.inl (fast9 165223105769985 0 2 3 9 8 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
        · exact Or.inr (fast10 176364329408545 0 1 5 4 6 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_0 G b0_11))
  · rcases e21 G with r2_5|b2_5
    · rcases e14 G with r1_6|b1_6
      · rcases e53 G with r7_9|b7_9
        · exact Or.inl (fast9 8067082616865 0 1 6 7 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
        · rcases e29 G with r3_5|b3_5
          · exact Or.inl (fast9 5498689980705 0 1 6 7 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e7 G with r0_9|b0_9
            · rcases e9 G with r0_11|b0_11
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 167125824521505 0 1 6 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e2 G with r0_4|b0_4
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 5524461484065 0 1 6 7 10 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_0 G r0_5))
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 8349422072865 0 1 3 2 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 111051807328545 0 1 6 7 10 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 6151524974625 0 1 6 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 5498691217185 0 1 6 7 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 111777119944720 1 7 6 3 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 169687296520225 0 1 3 8 9 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 6151524974625 0 1 6 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 241685915425 0 1 9 7 6 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
              · rcases e44 G with r5_8|b5_8
                · exact Or.inl (fast9 6151524974625 0 1 6 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                · exact Or.inr (fast10 175952804288545 0 1 7 6 4 5 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_0 G b0_11))
            · exact Or.inr (fast10 726728538145 0 1 7 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e7 G with r0_9|b0_9
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 8351113036545 0 5 2 3 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
          · rcases e44 G with r5_8|b5_8
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 6151474655745 0 2 3 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e22 G with r2_6|b2_6
                · exact Or.inl (fast9 6151524975105 0 2 6 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e41 G with r4_11|b4_11
                  · rcases e8 G with r0_10|b0_10
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 113902538207745 0 2 3 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 150783423628545 0 9 8 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 8349422072865 0 1 3 2 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                            · rcases e48 G with r6_8|b6_8
                              · exact Or.inl (fast9 6152124629505 0 2 5 4 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 6006917825025 0 2 5 4 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 78719857393665 0 5 4 11 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 93011819508225 0 2 3 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e9 G with r0_11|b0_11
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 113903124414465 0 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                          · rcases e19 G with r1_11|b1_11
                                            · rcases e53 G with r7_9|b7_9
                                              · exact Or.inl (fast9 63181121912865 0 1 11 4 5 8 9 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_0 G r0_10))
                                              · rcases e4 G with r0_6|b0_6
                                                · exact Or.inl (fast9 60501213315105 0 1 11 4 5 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 r8_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                                · exact Or.inr (fast10 297335813665 0 1 7 9 8 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_0 G b0_6))
                                            · rcases e2 G with r0_4|b0_4
                                              · rcases e39 G with r4_9|b4_9
                                                · rcases e12 G with r1_4|b1_4
                                                  · exact Or.inl (fast9 132240170483745 0 1 4 9 8 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                                  · exact Or.inr (fast10 186186902701840 1 4 5 6 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                                                · exact Or.inr (fast10 186186869278480 1 6 5 4 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                                              · exact Or.inr (fast10 507755775265 0 1 7 3 2 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 186325143684385 0 1 7 6 2 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_0 G b0_11))
                                · rcases e42 G with r5_6|b5_6
                                  · rcases e18 G with r1_10|b1_10
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 162879495471105 0 9 8 10 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_0 G r0_11))
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 5052331733505 0 2 3 10 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_0 G r0_9))
                                        · exact Or.inr (fast10 186325143684385 0 1 7 6 2 8 9 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_3 G b3_9) b3_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 74112496064545 0 1 10 11 3 9 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 226182522145 0 1 9 8 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 111776561854480 1 6 4 5 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 169832469267745 0 1 7 6 2 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 5052331733505 0 2 3 10 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · exact Or.inr (fast10 106279557494800 1 7 6 5 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 95284436957200 1 7 6 4 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
            · rcases e5 G with r0_7|b0_7
              · rcases e41 G with r4_11|b4_11
                · rcases e18 G with r1_10|b1_10
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 3951375447585 0 1 10 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 73669835818785 0 1 10 11 4 5 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 73669701633825 0 1 10 11 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_0 G r0_7))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 6006917825025 0 2 5 4 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 113902537220865 0 3 2 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                              · rcases e37 G with r4_7|b4_7
                                · rcases e48 G with r6_8|b6_8
                                  · exact Or.inl (fast9 3317418101025 0 1 10 8 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 3660931598625 0 1 10 8 9 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 297299061025 0 1 7 9 8 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 507751213345 0 1 7 4 5 8 9 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 169350616352545 0 1 6 4 5 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169351153223440 1 7 6 4 5 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                · rcases e23 G with r2_7|b2_7
                  · rcases e18 G with r1_10|b1_10
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 3919028946465 0 1 10 4 5 2 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e2 G with r0_4|b0_4
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 3953097983265 0 1 10 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 126446393640225 0 1 10 3 2 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_5 r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 3300271932705 0 1 10 3 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 106279557494800 1 7 6 5 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                                · exact Or.inr (fast10 158699921907745 0 1 7 6 9 8 5 4 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_0 G b0_3))
                          · exact Or.inr (fast10 378839656225 0 1 7 6 9 3 2 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 111777119944720 1 7 6 3 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 169351155565840 1 7 6 3 2 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 106279813469200 1 6 7 2 3 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (fast10 234771465505 0 1 9 3 2 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e46 G with r5_10|b5_10
          · rcases e41 G with r4_11|b4_11
            · rcases e30 G with r3_6|b3_6
              · exact Or.inl (fast9 129743791337985 0 2 3 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
              · rcases e18 G with r1_10|b1_10
                · rcases e44 G with r5_8|b5_8
                  · rcases e31 G with r3_7|b3_7
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 3742082533665 0 1 10 7 6 9 8 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_0 G r0_2))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 3734209857825 0 1 10 5 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 3321993660705 0 1 10 5 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 91261445114145 0 1 10 4 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e13 G with r1_5|b1_5
                              · exact Or.inl (fast9 94559882479905 0 1 5 4 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 106279053064225 0 1 5 4 6 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e29 G with r3_5|b3_5
                      · rcases e22 G with r2_6|b2_6
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 3734344042785 0 1 10 5 8 9 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 3805480749345 0 1 10 4 5 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_0 G r0_2))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 3667909708065 0 1 10 4 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 73669298948385 0 1 10 11 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · exact Or.inr (fast10 727515953185 0 1 6 4 5 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 3667909708065 0 1 10 4 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 161988994954785 0 1 10 8 9 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 r5_11 (r11_0 G r0_11))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 3742082533665 0 1 10 7 6 9 8 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_0 G r0_2))
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 3742334191905 0 1 10 6 7 9 8 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_0 G r0_2))
                                      · rcases e43 G with r5_7|b5_7
                                        · rcases e48 G with r6_8|b6_8
                                          · exact Or.inl (fast9 3325469690145 0 1 10 7 6 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_8 (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e59 G with r9_11|b9_11
                                            · exact Or.inl (fast9 162209445445665 0 1 10 6 7 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                            · rcases e34 G with r3_10|b3_10
                                              · exact Or.inl (fast9 162729423286785 0 2 3 10 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                                              · exact Or.inr (fast10 167835309471265 0 1 7 6 8 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 727515953185 0 1 6 4 5 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 111777396324385 0 1 7 6 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 169694208493345 0 1 6 4 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 176365114857505 0 1 7 6 4 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 726728538145 0 1 7 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 718138611745 0 1 7 6 4 5 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_0 G b0_9))
                · rcases e5 G with r0_7|b0_7
                  · rcases e45 G with r5_9|b5_9
                    · rcases e29 G with r3_5|b3_5
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 6629689209345 0 2 3 5 4 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 148805857063425 0 2 3 5 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_8 G) r8_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                          · exact Or.inr (fast10 74394571405345 0 1 10 11 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 726728538145 0 1 7 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 169694195844880 1 6 4 5 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 111777111111745 0 7 6 1 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 106279838513185 0 1 7 6 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 149122143588385 0 1 7 6 4 5 10 11 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_0 G b0_9))
    · rcases e7 G with r0_9|b0_9
      · rcases e57 G with r8_11|b8_11
        · rcases e30 G with r3_6|b3_6
          · exact Or.inl (fast9 130396616405505 0 2 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
          · rcases e18 G with r1_10|b1_10
            · rcases e2 G with r0_4|b0_4
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 128669763305505 0 1 6 7 10 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_8 G r8_10) r8_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 127097752584225 0 1 10 7 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 129743790351105 0 3 2 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 3805346568225 0 1 10 4 5 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                          · rcases e58 G with r9_10|b9_10
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 6151474651905 0 3 2 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_7 r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 6151474655745 0 2 3 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 126469612541985 0 1 10 4 5 8 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_8 r8_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 91276651759905 0 1 10 8 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) r8_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e4 G with r0_6|b0_6
                                          · exact Or.inl (fast9 78501419024385 0 4 5 11 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                                          · exact Or.inr (fast10 225928774945 0 1 9 8 2 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 169832720925985 0 1 6 7 2 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 111776561854480 1 6 4 5 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 151321132168720 1 6 7 4 5 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 128197029330945 0 6 7 10 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 507784759585 0 1 7 4 5 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 169350616352545 0 1 6 4 5 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 653965764385 0 1 6 7 4 5 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
              · exact Or.inr (fast10 443264161825 0 1 7 6 3 9 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) (b4_0 G b0_4))
            · rcases e39 G with r4_9|b4_9
              · rcases e5 G with r0_7|b0_7
                · rcases e44 G with r5_8|b5_8
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 6151524974625 0 1 6 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 94865495097345 0 5 4 9 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                        · exact Or.inr (fast10 169475188295440 1 9 8 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                      · exact Or.inr (fast10 169875139229200 1 7 6 4 5 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 169351153223440 1 7 6 4 5 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 73670122296865 0 1 10 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 169694745364240 1 7 6 4 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
        · exact Or.inr (fast10 141463930566160 1 7 6 4 5 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
      · rcases e32 G with r3_8|b3_8
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 113610484888065 0 2 3 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
          · exact Or.inr (fast10 159017748236065 0 1 7 6 4 5 2 3 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_0 G b0_9))
        · exact Or.inr (fast10 726728541985 0 1 7 6 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_254 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (b0_5 : G.blue 0 5) (r3_7 : G.red 3 7) (r6_10 : G.red 6 10) (r2_8 : G.red 2 8) (r8_11 : G.red 8 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · exact Or.inl (fast9 58293275887905 0 1 11 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
  · rcases e25 G with r2_9|b2_9
    · rcases e11 G with r1_3|b1_3
      · exact Or.inl (fast9 7178047994145 0 1 3 7 6 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
      · rcases e54 G with r7_10|b7_10
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 111631619066145 0 1 6 7 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
          · rcases e58 G with r9_10|b9_10
            · rcases e42 G with r5_6|b5_6
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 7732640024865 0 1 4 5 6 7 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 7178302785825 0 1 5 6 7 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 5787057979905 0 2 8 9 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                    · rcases e28 G with r3_4|b3_4
                      · exact Or.inl (fast9 8351115321600 2 3 4 5 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 9316662124800 2 3 7 6 5 4 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 r9_10 (r10_8 G r8_10) (r8_2 G r2_8))
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 130396084773120 2 3 7 6 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e6 G with r0_8|b0_8
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 140777307451905 0 2 3 7 6 5 4 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_8 G r8_11) (r8_0 G r0_8))
                                · rcases e55 G with r7_11|b7_11
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 8286690804225 0 2 4 5 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 9445511143680 2 3 7 6 5 4 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_9 G r9_10) (r9_2 G r2_9))
                                      · exact Or.inr (fast10 150856442148385 0 1 9 8 4 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 8286690804225 0 2 4 5 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 150635083543585 0 1 3 2 4 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 130396619669760 2 4 5 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
                                · exact Or.inr (fast10 93020405393185 0 1 5 10 11 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 150634513004065 0 1 4 6 7 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
              · rcases e38 G with r4_8|b4_8
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 6620427094305 0 1 5 4 8 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 6959726299425 0 1 4 8 9 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 5940822155520 2 3 7 6 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 10476504625665 0 2 3 7 5 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 10338925823265 0 1 7 3 2 9 8 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_0 G r0_10))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 9923643912705 0 2 3 5 4 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_0 G r0_10))
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 151141056786945 0 2 3 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 5512423049505 0 1 8 4 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 141399506056720 1 7 6 4 5 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                                · exact Or.inr (fast10 129743255341345 0 1 7 6 4 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 130396364747265 0 2 3 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 53502548591905 0 1 11 3 2 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e5 G with r0_7|b0_7
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 113265138205185 0 2 8 4 5 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 9305319617025 0 2 3 5 4 8 9 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 113548600553985 0 2 3 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e52 G with r7_8|b7_8
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 5787300694305 0 1 8 9 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e51 G with r6_11|b6_11
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 130105699664385 0 2 4 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                          · exact Or.inr (fast10 169612562355745 0 1 8 9 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 169612695066145 0 1 8 9 3 2 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 b5_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169622879875105 0 1 3 9 8 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169325384533825 0 7 6 1 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169325954828065 0 1 4 7 6 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_5 G b5_6) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e55 G with r7_11|b7_11
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 109432881023265 0 1 10 6 7 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e20 G with r2_4|b2_4
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 128669511655680 2 3 7 6 10 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) r8_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 8350862557440 2 4 5 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 9305318491425 0 1 5 4 2 8 9 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) r9_10 (r10_7 G r7_10) (r7_0 G r0_7))
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 8132923425825 0 1 4 2 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e45 G with r5_9|b5_9
                                    · exact Or.inl (fast9 8068503110145 0 2 4 5 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 5787300694305 0 1 8 9 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e33 G with r3_9|b3_9
                                        · exact Or.inl (fast9 113548600553985 0 2 3 9 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                        · rcases e4 G with r0_6|b0_6
                                          · exact Or.inl (fast9 74103520265985 0 6 10 11 8 9 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_0 G r0_7))
                                          · exact Or.inr (fast10 74109838446625 0 1 10 11 3 9 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_0 G b0_6))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e44 G with r5_8|b5_8
                                  · exact Or.inl (fast9 6971613323520 2 3 7 6 9 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 151076632277505 0 2 3 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 169694753914945 0 7 6 1 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 70951405760545 0 1 3 11 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e43 G with r5_7|b5_7
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 7732388366625 0 1 4 5 7 6 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 7178051127585 0 1 5 7 6 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 5787309638145 0 2 8 9 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 8350863663360 2 3 4 5 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 5787300694305 0 1 8 9 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e53 G with r7_9|b7_9
                                        · rcases e7 G with r0_9|b0_9
                                          · exact Or.inl (fast9 130396364747265 0 2 3 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                          · exact Or.inr (fast10 113975549449345 0 5 4 2 3 11 10 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10) b1_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 509115446305 0 1 3 2 4 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                            · exact Or.inr (fast10 73669840164385 0 1 10 11 3 2 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 b4_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                          · exact Or.inr (fast10 73670123279905 0 1 10 11 3 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 73669303424545 0 1 10 11 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 130396364747265 0 2 3 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                    · exact Or.inr (fast10 71096044367905 0 1 3 11 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e21 G with r2_5|b2_5
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 111081621561600 2 3 7 6 10 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                · rcases e43 G with r5_7|b5_7
                  · rcases e5 G with r0_7|b0_7
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 7724905727265 0 1 4 5 2 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 113273725781025 0 1 5 2 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 75881175908865 0 2 8 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 8068502127105 0 2 5 4 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                              · rcases e23 G with r2_7|b2_7
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 111053166293505 0 2 3 6 10 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_0 G r0_7))
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 111632978031105 0 2 3 6 10 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 76280643530785 0 1 3 11 10 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 132560995378465 0 1 6 7 2 3 11 10 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_0 G b0_4))
                            · exact Or.inr (fast10 95073457487905 0 1 6 3 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 76311519834145 0 1 3 11 10 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 57546532913185 0 1 11 10 9 8 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
              · rcases e37 G with r4_7|b4_7
                · rcases e38 G with r4_8|b4_8
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 7732387383585 0 1 5 4 7 6 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 7178048178465 0 1 4 7 6 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 111631367407905 0 1 7 6 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · exact Or.inr (fast10 151320880510480 1 7 6 4 5 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e8 G with r0_10|b0_10
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 9931310982945 0 1 4 5 7 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_8 r8_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 130103160047905 0 1 4 8 9 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                      · exact Or.inr (fast10 169548135630625 0 1 9 8 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 57546532913185 0 1 11 10 9 8 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                · exact Or.inr (fast10 151321132168720 1 6 7 4 5 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
        · rcases e44 G with r5_8|b5_8
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 111081620578560 2 3 7 6 10 11 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
            · rcases e53 G with r7_9|b7_9
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 4833767622945 0 1 6 10 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 111051809585185 0 1 6 7 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 111257917683745 0 1 9 7 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 57901905813520 1 3 11 10 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
    · rcases e53 G with r7_9|b7_9
      · rcases e55 G with r7_11|b7_11
        · rcases e48 G with r6_8|b6_8
          · rcases e18 G with r1_10|b1_10
            · exact Or.inl (fast9 3734272772385 0 1 10 6 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e38 G with r4_8|b4_8
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 23457990945 0 1 5 4 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 5516717951265 0 1 4 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 111081621561600 2 3 7 6 10 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 7724905869825 0 2 3 5 4 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) r4_8 r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                        · rcases e52 G with r7_8|b7_8
                          · rcases e14 G with r1_6|b1_6
                            · exact Or.inl (fast9 111069783689505 0 1 6 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e49 G with r6_9|b6_9
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 95147601703425 0 2 3 7 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 111712101693505 0 5 4 1 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 74148460713505 0 1 10 11 3 2 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 508226148385 0 1 4 6 7 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_0 G b0_5))
                      · exact Or.inr (fast10 73670122296865 0 1 10 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 74182686234145 0 1 10 11 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 53219085075745 0 1 11 3 2 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 105761299059745 0 1 9 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 53190899352865 0 1 11 3 2 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_255 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (b0_5 : G.blue 0 5) (r3_7 : G.red 3 7) (r6_10 : G.red 6 10) (r2_8 : G.red 2 8) (b8_11 : G.blue 8 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e22 G with r2_6|b2_6
    · rcases e13 G with r1_5|b1_5
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 8066086209825 0 1 5 4 9 8 10 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_2 G r2_6) (r2_0 G r0_2))
        · rcases e45 G with r5_9|b5_9
          · exact Or.inl (fast9 6895304739105 0 1 5 9 8 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 5499541293345 0 1 5 4 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e15 G with r1_7|b1_7
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 94559882479905 0 1 5 4 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 6620427094305 0 1 5 4 8 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 r8_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 8351030203425 0 1 5 2 3 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                      · rcases e5 G with r0_7|b0_7
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 75868822079265 0 1 5 11 10 6 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_3 G) r3_7 (r7_0 G r0_7))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 9240893740065 0 1 5 2 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_7 G r7_10) (r7_0 G r0_7))
                            · rcases e55 G with r7_11|b7_11
                              · rcases e14 G with r1_6|b1_6
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 132377606095905 0 1 5 2 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 131943160108065 0 1 5 2 3 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                    · rcases e23 G with r2_7|b2_7
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 7732387383585 0 1 5 4 7 6 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 8068501865505 0 1 5 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                          · exact Or.inr (fast10 105761866273825 0 1 9 2 3 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                      · exact Or.inr (fast10 105761863923745 0 1 9 4 5 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                                · rcases e23 G with r2_7|b2_7
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 7732387383585 0 1 5 4 7 6 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 130396341993505 0 1 6 7 4 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 516531250465 0 1 6 7 2 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                              · rcases e10 G with r1_2|b1_2
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 113613025051425 0 1 2 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 6895687471905 0 1 2 9 8 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 105761299059745 0 1 9 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e25 G with r2_9|b2_9
                                      · exact Or.inl (fast9 8068501865505 0 1 5 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 105761299059745 0 1 9 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 132149175469345 0 1 9 3 2 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 167495145571105 0 1 2 3 9 8 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 7178047994145 0 1 3 7 6 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · exact Or.inr (fast10 70805379100705 0 1 3 11 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 113458691986465 0 1 9 2 3 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 129965721225505 0 1 9 8 4 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
              · exact Or.inr (fast10 130396090335265 0 1 7 6 4 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
      · rcases e53 G with r7_9|b7_9
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 57691695221025 0 1 11 10 6 7 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
          · rcases e12 G with r1_4|b1_4
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 94559883462945 0 1 4 5 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 75868282259745 0 1 4 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 5499542276385 0 1 4 5 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 371787532065 0 1 4 5 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_0 G r0_7))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 435675171105 0 1 4 5 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e30 G with r3_6|b3_6
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 298903107105 0 1 4 9 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 6894345292065 0 1 7 9 8 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 151076357865505 0 1 7 6 4 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e25 G with r2_9|b2_9
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 9897840440865 0 1 4 5 6 2 3 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_10 (r10_0 G r0_10))
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 10412074685985 0 1 4 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 88186544545825 0 1 9 8 11 3 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_3 G b3_11) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 53137480709665 0 1 11 8 9 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 169548252086305 0 1 9 8 5 4 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_3 G b3_6) b3_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 141464749438480 1 5 4 6 7 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                    · exact Or.inr (fast10 94784181501985 0 1 9 8 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e23 G with r2_7|b2_7
              · rcases e2 G with r0_4|b0_4
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 129743538696705 0 2 3 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                  · rcases e45 G with r5_9|b5_9
                    · exact Or.inl (fast9 6005447012865 0 2 3 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 8067031314945 0 2 3 7 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 148804511281665 0 2 3 7 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 6894345292065 0 1 7 9 8 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 10412614636545 0 4 5 2 3 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 141463930566160 1 7 6 4 5 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                              · exact Or.inr (fast10 169841065787425 0 1 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e27 G with r2_11|b2_11
                            · rcases e5 G with r0_7|b0_7
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 443732804385 0 1 2 3 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 7178233135905 0 1 2 3 7 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_10 (r10_8 G r8_10) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                  · rcases e15 G with r1_7|b1_7
                                    · rcases e1 G with r0_3|b0_3
                                      · exact Or.inl (fast9 76375255978785 0 1 2 11 10 8 9 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 94781497188385 0 1 9 8 11 10 5 4 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 106133820362785 0 1 7 6 3 11 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 123517509271585 0 1 4 5 9 8 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_3 G b3_11) b3_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 88184413845025 0 1 9 8 11 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 149159992963600 1 2 3 6 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                · rcases e30 G with r3_6|b3_6
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 167569558352385 0 2 3 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 130039540097280 2 3 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 148804570456320 2 3 6 7 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 8067082625280 2 3 6 7 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                            · rcases e15 G with r1_7|b1_7
                              · exact Or.inl (fast9 6894345292065 0 1 7 9 8 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                              · rcases e8 G with r0_10|b0_10
                                · rcases e33 G with r3_9|b3_9
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 10322819699745 0 1 8 2 3 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_10 (r10_0 G r0_10))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 10412695241505 0 1 2 3 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                      · rcases e45 G with r5_9|b5_9
                                        · rcases e37 G with r4_7|b4_7
                                          · exact Or.inl (fast9 10412081099265 0 2 3 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 10412164657665 0 2 3 7 6 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                            · exact Or.inr (fast10 94560309429025 0 1 2 3 11 10 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 130396090335265 0 1 7 6 4 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 10412695241505 0 1 2 3 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 132310773613345 0 1 2 3 9 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 169841598333025 0 5 4 6 7 1 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 6894345292065 0 1 7 9 8 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 141463930566160 1 7 6 4 5 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 9239436468480 2 3 7 4 5 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_2 G r2_6))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e34 G with r3_10|b3_10
                          · rcases e47 G with r5_11|b5_11
                            · exact Or.inl (fast9 113250508507425 0 1 7 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 8350322410785 0 1 7 3 2 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 8066754185505 0 1 7 4 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_9 (r9_8 G) r8_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 113250507524385 0 1 7 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e52 G with r7_8|b7_8
                                        · rcases e25 G with r2_9|b2_9
                                          · rcases e9 G with r0_11|b0_11
                                            · exact Or.inl (fast9 167568954377505 0 1 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                                            · rcases e32 G with r3_8|b3_8
                                              · exact Or.inl (fast9 6078251165985 0 1 7 6 10 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_3 G r3_10) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                              · rcases e26 G with r2_10|b2_10
                                                · rcases e55 G with r7_11|b7_11
                                                  · rcases e46 G with r5_10|b5_10
                                                    · exact Or.inl (fast9 7177701165345 0 1 7 4 5 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                    · exact Or.inr (fast10 186040912924705 0 1 9 8 3 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                                  · exact Or.inr (fast10 176293782188065 0 1 4 5 9 8 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                                                · exact Or.inr (fast10 186186836703265 0 1 4 5 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 53137480709665 0 1 11 8 9 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                        · exact Or.inr (fast10 88689049034785 0 1 4 5 11 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_3 G b3_11) b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 141464785088545 0 1 4 5 7 6 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 88184413845025 0 1 9 8 11 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 94781483610145 0 1 9 8 11 10 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 106133819379745 0 1 7 6 3 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 88186544545825 0 1 9 8 11 3 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_3 G b3_11) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 141464749438480 1 5 4 6 7 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
        · rcases e18 G with r1_10|b1_10
          · rcases e1 G with r0_3|b0_3
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 94848027759105 0 2 8 9 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
              · rcases e10 G with r1_2|b1_2
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 7178299675425 0 1 2 6 7 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e45 G with r5_9|b5_9
                      · exact Or.inl (fast9 3659318925345 0 1 10 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 113251850687265 0 1 2 4 5 11 10 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_0 G r0_3))
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 8350859281185 0 1 2 3 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 3742074181665 0 1 10 7 6 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                              · rcases e40 G with r4_10|b4_10
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 6598487937825 0 1 2 6 7 10 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                  · rcases e15 G with r1_7|b1_7
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 7731819186465 0 1 7 6 5 4 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_8 G r8_10) (r8_2 G r2_8) (r2_0 G r0_2))
                                      · rcases e39 G with r4_9|b4_9
                                        · exact Or.inl (fast9 6013827025185 0 1 7 6 10 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 5532798028065 0 1 7 6 10 4 5 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_2 G r2_8) (r2_0 G r0_2))
                                          · rcases e55 G with r7_11|b7_11
                                            · rcases e21 G with r2_5|b2_5
                                              · exact Or.inl (fast9 6599339250465 0 1 2 5 4 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                              · rcases e4 G with r0_6|b0_6
                                                · rcases e19 G with r1_11|b1_11
                                                  · exact Or.inl (fast9 59374786025505 0 1 11 7 6 10 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                                  · exact Or.inr (fast10 53466309805345 0 1 11 3 2 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                                · exact Or.inr (fast10 106135523709985 0 1 5 2 3 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                            · rcases e26 G with r2_10|b2_10
                                              · rcases e25 G with r2_9|b2_9
                                                · exact Or.inl (fast9 6895687471905 0 1 2 9 8 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) r8_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                                · exact Or.inr (fast10 123834195020065 0 1 5 4 6 7 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
                                              · exact Or.inr (fast10 130431868486945 0 1 5 3 2 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 141464216891425 0 1 7 6 4 5 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 3299950958625 0 1 10 6 7 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                  · exact Or.inr (fast10 149161080389665 0 1 5 7 6 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 159018567108385 0 1 5 4 6 7 2 3 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_9 G b9_11) (b9_0 G b0_9))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 111070119236385 0 1 2 8 10 11 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                      · exact Or.inr (fast10 105760443430945 0 1 9 7 6 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 88375271441185 0 1 2 3 11 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 158846768422945 0 1 5 4 6 7 9 8 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_0 G b0_3))
          · exact Or.inr (fast10 74103095099425 0 1 10 11 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 88184413841185 0 1 9 8 11 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
  · exact Or.inr (fast10 94783362629665 0 1 9 8 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_256 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (b0_5 : G.blue 0 5) (r3_7 : G.red 3 7) (r6_10 : G.red 6 10) (b2_8 : G.blue 2 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · rcases e40 G with r4_10|b4_10
    · rcases e13 G with r1_5|b1_5
      · exact Or.inl (fast9 5499541293345 0 1 5 4 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
      · rcases e53 G with r7_9|b7_9
        · rcases e8 G with r0_10|b0_10
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 4833717487905 0 1 4 10 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 92373841381665 0 1 8 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e55 G with r7_11|b7_11
                · rcases e21 G with r2_5|b2_5
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 150978421850625 0 2 5 4 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 62673244411425 0 1 11 7 3 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_0 G r0_10))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 8066830967040 2 3 7 6 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5))
                        · exact Or.inr (fast10 53283509585185 0 1 11 3 2 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57610275424545 0 1 11 10 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 151068075897345 0 2 3 7 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 52804352296225 0 1 11 3 2 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 53283509585185 0 1 11 3 2 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 129743792081185 0 1 4 6 7 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                · exact Or.inr (fast10 105568025531425 0 1 8 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 4833717487905 0 1 4 10 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 169694160193345 0 5 4 1 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
        · rcases e19 G with r1_11|b1_11
          · rcases e1 G with r0_3|b0_3
            · rcases e46 G with r5_10|b5_10
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 58780989560865 0 1 11 6 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                · rcases e55 G with r7_11|b7_11
                  · rcases e18 G with r1_10|b1_10
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 58274190170145 0 1 11 6 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 58274191153185 0 1 11 6 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 161630227095585 0 1 10 5 4 3 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 92373841381665 0 1 8 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 289216629025 0 1 8 9 7 6 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_5 (b5_0 G b0_5))
                          · exact Or.inr (fast10 176404594726945 0 1 5 4 6 7 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 169738519152400 1 5 4 6 7 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 105761299059745 0 1 9 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 57838300176640 2 3 11 10 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8))
            · exact Or.inr (fast10 517094025505 0 1 5 4 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 176365653694480 1 5 4 6 7 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_1 G b1_11))
    · exact Or.inr (fast10 132164744733985 0 1 9 8 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
  · exact Or.inr (fast10 123368785929505 0 1 9 8 2 3 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_257 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (b0_5 : G.blue 0 5) (r3_7 : G.red 3 7) (b6_10 : G.blue 6 10) (r2_9 : G.red 2 9) (r3_8 : G.red 3 8) (r4_7 : G.red 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e13 G with r1_5|b1_5
  · exact Or.inl (fast9 581166197025 0 1 5 4 7 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_3 G r3_7) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
  · rcases e24 G with r2_8|b2_8
    · rcases e47 G with r5_11|b5_11
      · exact Or.inl (fast9 113903343509760 2 3 7 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
      · rcases e53 G with r7_9|b7_9
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 57610275424545 0 1 11 10 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · rcases e20 G with r2_4|b2_4
            · rcases e51 G with r6_11|b6_11
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 92399614460160 2 4 5 10 11 6 7 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_2 G r2_8))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 73703333329185 0 1 10 11 6 7 3 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_2 G r2_8) (r2_0 G r0_2))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 111276278227200 2 3 9 8 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 92373841381665 0 1 8 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 113537605783585 0 1 8 9 3 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · rcases e14 G with r1_6|b1_6
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 10412124821025 0 1 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 26901764385 0 1 6 7 3 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 516520515105 0 1 6 7 4 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                      · exact Or.inr (fast10 167349228838945 0 1 9 8 5 4 6 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                · rcases e21 G with r2_5|b2_5
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 130039540097280 2 3 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 3318138557985 0 1 10 8 3 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167569494639105 0 2 5 4 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_7 r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e33 G with r3_9|b3_9
                            · rcases e12 G with r1_4|b1_4
                              · exact Or.inl (fast9 582240920865 0 1 4 5 2 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 363201050145 0 1 3 8 9 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 92786067513600 2 3 8 10 11 9 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                                      · rcases e44 G with r5_8|b5_8
                                        · rcases e16 G with r1_8|b1_8
                                          · exact Or.inl (fast9 565061187105 0 1 8 5 4 2 3 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                          · rcases e55 G with r7_11|b7_11
                                            · exact Or.inl (fast9 94795305918720 2 3 9 7 11 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4))
                                            · rcases e58 G with r9_10|b9_10
                                              · rcases e22 G with r2_6|b2_6
                                                · exact Or.inl (fast9 4627985015040 2 3 9 10 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6))
                                                · exact Or.inr (fast10 88248838350625 0 1 8 9 11 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_3 G b3_11) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 146524800090145 0 1 8 9 10 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                        · rcases e22 G with r2_6|b2_6
                                          · rcases e27 G with r2_11|b2_11
                                            · exact Or.inl (fast9 167569225109760 2 5 4 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_7 (r7_3 G r3_7) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11))
                                            · exact Or.inr (fast10 76592261309200 1 3 2 11 10 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9))
                                          · exact Or.inr (fast10 176574787105825 0 1 3 2 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_0 G b0_11))
                                    · exact Or.inr (fast10 148435523679265 0 1 3 2 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 148658861965345 0 1 9 8 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · rcases e23 G with r2_7|b2_7
                              · rcases e52 G with r7_8|b7_8
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 95140236690465 0 1 4 2 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 92374285420065 0 1 8 10 11 2 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_10 (r10_11 G) (r11_2 G r2_11) r2_5 (r5_4 G) r4_7 (r7_0 G r0_7))
                                      · exact Or.inr (fast10 113537605783585 0 1 8 9 3 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 113456001402145 0 1 9 3 2 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 176503378972705 0 1 5 4 6 7 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_0 G b0_11))
                              · exact Or.inr (fast10 176129756906785 0 1 9 3 2 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                      · rcases e44 G with r5_8|b5_8
                        · rcases e58 G with r9_10|b9_10
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 3317599471905 0 1 10 8 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167156912566785 0 2 3 7 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 4627669459200 2 3 9 10 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                                  · rcases e27 G with r2_11|b2_11
                                    · exact Or.inl (fast9 167633384382720 2 3 7 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11))
                                    · exact Or.inr (fast10 105762117928225 0 1 9 3 2 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 76384536035425 0 5 4 11 10 1 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                          · rcases e16 G with r1_8|b1_8
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 495536408865 0 1 8 5 4 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_7 r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 289112877345 0 1 8 9 7 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                · exact Or.inr (fast10 132150394765345 0 1 9 3 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 111341280428065 0 1 8 9 10 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 132167574618145 0 1 9 8 5 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e48 G with r6_8|b6_8
                      · rcases e33 G with r3_9|b3_9
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 7929676243200 2 3 9 7 6 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 3798445623585 0 1 10 8 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 444931986465 0 1 4 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167432152953345 0 2 3 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 130041141277185 0 2 3 9 8 10 11 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_0 G r0_7))
                                      · rcases e15 G with r1_7|b1_7
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 30976280865 0 1 7 4 5 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e59 G with r9_11|b9_11
                                            · exact Or.inl (fast9 130314475145505 0 1 7 6 8 10 11 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_10 (r10_11 G) (r11_9 G r9_11) (r9_2 G r2_9) (r2_0 G r0_2))
                                            · rcases e1 G with r0_3|b0_3
                                              · rcases e29 G with r3_5|b3_5
                                                · exact Or.inl (fast9 580631423265 0 1 7 4 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                                · rcases e44 G with r5_8|b5_8
                                                  · exact Or.inl (fast9 580632548385 0 1 7 2 4 5 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                                  · rcases e55 G with r7_11|b7_11
                                                    · exact Or.inl (fast9 76373913802785 0 1 7 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                                    · rcases e8 G with r0_10|b0_10
                                                      · exact Or.inl (fast9 10411806319905 0 1 7 4 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                                                      · exact Or.inr (fast10 134142721484065 0 1 4 5 2 3 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                                              · exact Or.inr (fast10 76072570300705 0 1 9 11 10 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                                        · rcases e44 G with r5_8|b5_8
                                          · rcases e34 G with r3_10|b3_10
                                            · rcases e59 G with r9_11|b9_11
                                              · exact Or.inl (fast9 94865492816385 0 2 3 9 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                              · rcases e11 G with r1_3|b1_3
                                                · exact Or.inl (fast9 32621540385 0 1 3 2 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                                · rcases e57 G with r8_11|b8_11
                                                  · exact Or.inl (fast9 92387170333185 0 2 3 10 11 8 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_0 G r0_7))
                                                  · exact Or.inr (fast10 149160024417040 1 3 2 5 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_1 G b1_9))
                                            · exact Or.inr (fast10 185818344163105 0 1 7 6 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 93085421823760 1 7 6 10 11 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 b5_8 (b8_9 G) (b9_1 G b1_9))
                                    · exact Or.inr (fast10 181421402724385 0 1 4 5 10 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_0 G b0_11))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 132174481793280 2 3 9 7 6 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4))
                                · exact Or.inr (fast10 94784181501985 0 1 9 8 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 113252536701985 0 1 5 2 3 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e16 G with r1_8|b1_8
                          · rcases e54 G with r7_10|b7_10
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 167140531782945 0 1 8 3 2 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_4 r4_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 186023764509985 0 1 9 3 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 94766182776865 0 1 9 3 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 113537605783585 0 1 8 9 3 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 129965804783905 0 1 9 8 6 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                    · exact Or.inr (fast10 123370093971745 0 1 9 8 7 6 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
            · rcases e15 G with r1_7|b1_7
              · rcases e48 G with r6_8|b6_8
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167568954377505 0 1 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 6627945384225 0 1 7 4 5 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e38 G with r4_8|b4_8
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 580631546145 0 1 7 3 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 443192477985 0 1 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · rcases e33 G with r3_9|b3_9
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 3798445623585 0 1 10 8 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) r7_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e55 G with r7_11|b7_11
                                    · exact Or.inl (fast9 76373913798945 0 1 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 108853071542305 0 1 10 6 7 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                · rcases e23 G with r2_7|b2_7
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 30976280865 0 1 7 4 5 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_6 r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 186023765493025 0 1 9 3 2 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_4 (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186094359434785 0 1 5 9 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 224792123425 0 1 9 8 7 6 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_5 (b5_0 G b0_5))
                        · exact Or.inr (fast10 150856442148385 0 1 9 8 4 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                    · exact Or.inr (fast10 111256911050785 0 1 9 6 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 113975683666960 1 5 4 2 3 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_1 G b1_9))
              · exact Or.inr (fast10 111051557926945 0 1 7 6 10 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
        · rcases e21 G with r2_5|b2_5
          · rcases e28 G with r3_4|b3_4
            · rcases e51 G with r6_11|b6_11
              · exact Or.inl (fast9 113903690522880 2 3 4 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9))
              · rcases e6 G with r0_8|b0_8
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 39786534945 0 1 6 7 3 4 5 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_0 G r0_8))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 131981660996385 0 1 2 3 4 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_7 r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 590025683745 0 1 2 5 4 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e16 G with r1_8|b1_8
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 131981392626465 0 1 2 3 7 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) r4_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 298651706145 0 1 2 9 8 3 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 150645984544545 0 1 8 3 4 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 88513273165345 0 1 5 4 11 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 105842903437345 0 1 8 9 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 169807524954145 0 1 5 4 6 7 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_3 G b3_9) b3_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e44 G with r5_8|b5_8
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 57214609942305 0 1 11 10 7 3 2 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_5 r5_8 (r8_0 G r0_8))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 130332125049345 0 2 3 4 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 88375271441185 0 1 2 3 11 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 88551330956065 0 1 2 3 11 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                      · exact Or.inr (fast10 94560024347425 0 1 2 3 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · rcases e11 G with r1_3|b1_3
                  · rcases e40 G with r4_10|b4_10
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 57754425583905 0 1 11 10 4 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 6893431372065 0 1 3 9 8 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) r8_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                        · exact Or.inr (fast10 130403884367905 0 1 5 4 6 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 111714367701025 0 1 5 4 10 11 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 71032439713825 0 1 3 11 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 129949699244065 0 1 9 7 6 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 129949698656545 0 1 9 7 6 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
    · exact Or.inr (fast10 111776593311760 1 5 4 6 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))

theorem b910_258 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (b0_5 : G.blue 0 5) (r3_7 : G.red 3 7) (b6_10 : G.blue 6 10) (r2_9 : G.red 2 9) (r3_8 : G.red 3 8) (b4_7 : G.blue 4 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e19 G with r1_11|b1_11
  · rcases e48 G with r6_8|b6_8
    · exact Or.inl (fast9 57198059227425 0 1 11 10 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
    · rcases e28 G with r3_4|b3_4
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 57196088355105 0 1 11 10 8 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
        · exact Or.inr (fast10 129965804783905 0 1 9 8 6 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
      · exact Or.inr (fast10 129965805371425 0 1 9 8 6 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_3 G b3_11) b3_4 (b4_5 G) (b5_0 G b0_5))
  · rcases e24 G with r2_8|b2_8
    · rcases e33 G with r3_9|b3_9
      · rcases e38 G with r4_8|b4_8
        · rcases e21 G with r2_5|b2_5
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 94588947144960 2 3 7 6 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
            · rcases e10 G with r1_2|b1_2
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 28072833825 0 1 2 5 4 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 26902747425 0 1 6 7 3 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 167632578085665 0 1 2 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 9445511143680 2 3 7 6 5 4 8 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_10 (r10_9 G r9_10) (r9_2 G r2_9))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e52 G with r7_8|b7_8
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 109149882976545 0 1 10 9 8 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                · rcases e44 G with r5_8|b5_8
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 6970740917025 0 1 2 3 9 10 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_10 (r10_8 G r8_10) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 109148012742945 0 1 10 9 8 11 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 3798193965345 0 1 10 8 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e20 G with r2_4|b2_4
                                          · rcases e47 G with r5_11|b5_11
                                            · exact Or.inl (fast9 109148011759905 0 1 10 9 8 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                            · rcases e29 G with r3_5|b3_5
                                              · exact Or.inl (fast9 3659320027425 0 1 10 8 9 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                              · rcases e48 G with r6_8|b6_8
                                                · exact Or.inl (fast9 3596867373345 0 1 10 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                                · exact Or.inr (fast10 176146902126625 0 1 9 8 6 7 4 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_0 G b0_11))
                                          · exact Or.inr (fast10 105760695089185 0 1 9 6 7 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 186042822295585 0 1 9 8 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186042287521825 0 1 9 8 7 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e23 G with r2_7|b2_7
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 132582218277120 2 3 7 6 8 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_4 G r4_8) r4_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 10476868092705 0 1 2 3 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                    · rcases e44 G with r5_8|b5_8
                                      · rcases e12 G with r1_4|b1_4
                                        · exact Or.inl (fast9 23458973985 0 1 4 5 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e52 G with r7_8|b7_8
                                          · rcases e13 G with r1_5|b1_5
                                            · exact Or.inl (fast9 23457990945 0 1 5 4 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e20 G with r2_4|b2_4
                                              · rcases e47 G with r5_11|b5_11
                                                · exact Or.inl (fast9 132582224175360 2 3 7 6 8 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_5 G r5_8) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9))
                                                · rcases e55 G with r7_11|b7_11
                                                  · exact Or.inl (fast9 76309499224320 2 3 7 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                                                  · rcases e26 G with r2_10|b2_10
                                                    · rcases e6 G with r0_8|b0_8
                                                      · rcases e22 G with r2_6|b2_6
                                                        · rcases e15 G with r1_7|b1_7
                                                          · exact Or.inl (fast9 148885846643745 0 1 7 2 3 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                                          · rcases e2 G with r0_4|b0_4
                                                            · exact Or.inl (fast9 31516607265 0 1 2 3 7 6 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                                            · rcases e27 G with r2_11|b2_11
                                                              · rcases e40 G with r4_10|b4_10
                                                                · exact Or.inl (fast9 6979330720545 0 1 2 3 9 10 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_10 (r10_4 G r4_10) (r4_5 G) r5_8 (r8_0 G r0_8))
                                                                · rcases e46 G with r5_10|b5_10
                                                                  · exact Or.inl (fast9 6979329737505 0 1 2 3 9 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 r9_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_0 G r0_8))
                                                                  · rcases e49 G with r6_9|b6_9
                                                                    · exact Or.inl (fast9 9317226922785 0 1 2 3 7 6 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                                                    · rcases e16 G with r1_8|b1_8
                                                                      · rcases e43 G with r5_7|b5_7
                                                                        · exact Or.inl (fast9 590026666785 0 1 2 4 5 7 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_0 G r0_8))
                                                                        · rcases e1 G with r0_3|b0_3
                                                                          · exact Or.inl (fast9 28040270625 0 1 2 4 5 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                                                          · exact Or.inr (fast10 167333342912545 0 1 9 6 7 4 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                                                                      · exact Or.inr (fast10 169614791606305 0 1 8 9 6 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_0 G b0_10))
                                                              · rcases e29 G with r3_5|b3_5
                                                                · exact Or.inl (fast9 40673501985 0 1 2 4 5 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                                                                · exact Or.inr (fast10 134142721480225 0 1 4 5 3 2 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                                                        · exact Or.inr (fast10 169326236960545 0 1 5 4 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                                      · exact Or.inr (fast10 113912534204545 0 5 4 6 7 11 10 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10) b1_9 (b9_8 G) (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 134142117513505 0 1 4 5 6 7 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_10 (b10_0 G b0_10))
                                              · exact Or.inr (fast10 169326203537185 0 1 5 6 7 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 186042287521825 0 1 9 8 7 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) b5_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186042822295585 0 1 9 8 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 92361185650465 0 1 6 10 11 3 2 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 186325431156865 0 5 4 7 6 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 94783614287905 0 1 9 8 11 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e29 G with r3_5|b3_5
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 40071881505 0 1 2 6 7 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                          · exact Or.inr (fast10 132603980218465 0 5 4 7 6 1 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_7 (b7_6 G) (b6_1 G b1_6) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 92567726743585 0 1 9 10 11 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 92565280483105 0 1 9 10 11 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 94560276005665 0 1 2 3 11 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
          · rcases e8 G with r0_10|b0_10
            · rcases e48 G with r6_8|b6_8
              · rcases e57 G with r8_11|b8_11
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 150664281871905 0 1 6 7 3 2 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 r8_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e58 G with r9_10|b9_10
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 151076279960865 0 1 7 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 10466838738465 0 1 5 4 8 2 3 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_2 G r2_8) (r2_3 G) r3_9 r9_10 (r10_0 G r0_10))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 95056216426785 0 1 4 8 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 129743540422945 0 1 4 7 6 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                    · exact Or.inr (fast10 151321132168720 1 6 7 4 5 2 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_1 G b1_9))
                · exact Or.inr (fast10 94783614287905 0 1 9 8 11 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 129965804783905 0 1 9 8 6 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
            · exact Or.inr (fast10 63773979657505 0 1 11 3 2 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_0 G b0_10))
        · rcases e47 G with r5_11|b5_11
          · rcases e22 G with r2_6|b2_6
            · rcases e21 G with r2_5|b2_5
              · exact Or.inl (fast9 57610696945920 2 5 11 10 8 9 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 r5_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_2 G r2_6))
              · rcases e8 G with r0_10|b0_10
                · rcases e53 G with r7_9|b7_9
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 10412661691425 0 1 6 2 3 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 74393169974800 1 6 10 11 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (fast10 129949698656545 0 1 9 7 6 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                · exact Or.inr (fast10 169548135630625 0 1 9 8 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e18 G with r1_10|b1_10
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 74247104915745 0 1 10 11 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · exact Or.inr (fast10 225077205025 0 1 9 8 4 7 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_0 G b0_5))
              · exact Or.inr (fast10 73669555082785 0 1 10 11 3 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 167350844588065 0 1 9 8 4 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
      · exact Or.inr (fast10 94766434435105 0 1 9 3 11 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
    · rcases e51 G with r6_11|b6_11
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 113903690330625 0 2 3 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_8 G r8_10) (r8_9 G) (r9_0 G r0_9))
        · exact Or.inr (fast10 111776593311745 0 5 4 6 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 123368785929505 0 1 9 8 2 3 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_259 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (b0_5 : G.blue 0 5) (b3_7 : G.blue 3 7) (r2_8 : G.red 2 8) (r9_10 : G.red 9 10) (r8_11 : G.red 8 11) (r1_10 : G.red 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e52 G with r7_8|b7_8
  · rcases e30 G with r3_6|b3_6
    · exact Or.inl (fast9 3596615715105 0 1 10 9 8 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
    · rcases e40 G with r4_10|b4_10
      · rcases e42 G with r5_6|b5_6
        · exact Or.inl (fast9 3334879840545 0 1 10 4 5 6 7 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_0 G r0_2))
        · rcases e29 G with r3_5|b3_5
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 3596505614625 0 1 10 9 8 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 3594895395105 0 1 10 9 8 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 161662574552865 0 1 10 4 5 3 2 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 r8_11 (r11_0 G r0_11))
                · exact Or.inr (fast10 176147470323745 0 1 9 8 4 5 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_0 G b0_11))
          · rcases e59 G with r9_11|b9_11
            · rcases e38 G with r4_8|b4_8
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 111566073891105 0 1 5 4 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 74036655098145 0 1 10 11 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 3334628182305 0 1 10 4 5 7 6 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_0 G r0_2))
                      · rcases e32 G with r3_8|b3_8
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 3604920437025 0 1 10 9 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_7 G r7_9) (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 3740922054945 0 1 10 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 5528495753505 0 1 7 6 10 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_4 G r4_10) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 3330042792225 0 1 10 4 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e8 G with r0_10|b0_10
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 108881721461025 0 1 10 4 5 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e23 G with r2_7|b2_7
                                          · exact Or.inl (fast9 161663978337825 0 1 10 6 7 2 3 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 r8_11 (r11_0 G r0_11))
                                          · rcases e19 G with r1_11|b1_11
                                            · exact Or.inl (fast9 57206363949345 0 1 11 10 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e34 G with r3_10|b3_10
                                              · exact Or.inl (fast9 163309236007425 0 2 3 10 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                              · exact Or.inr (fast10 57176629007905 0 1 11 10 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 169325669746465 0 1 7 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 129949698656545 0 1 9 7 6 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                            · exact Or.inr (fast10 176129184274465 0 1 9 7 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
                        · rcases e55 G with r7_11|b7_11
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 109368456513825 0 1 10 6 7 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                            · exact Or.inr (fast10 113473181274145 0 1 9 8 3 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 105778478927905 0 1 9 8 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · rcases e55 G with r7_11|b7_11
                      · rcases e9 G with r0_11|b0_11
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 162208030152225 0 1 10 4 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 109368456513825 0 1 10 6 7 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                            · exact Or.inr (fast10 129965804783905 0 1 9 8 6 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
                        · exact Or.inr (fast10 176145290401825 0 1 9 8 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_0 G b0_11))
                      · exact Or.inr (fast10 123370345629985 0 1 9 8 6 7 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
              · rcases e9 G with r0_11|b0_11
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 162208035374625 0 1 10 4 5 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 225328859425 0 1 9 8 4 6 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_0 G b0_5))
                · exact Or.inr (fast10 176147470323745 0 1 9 8 4 5 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_0 G b0_11))
            · rcases e23 G with r2_7|b2_7
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 5942090664225 0 1 5 4 10 9 8 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_0 G r0_2))
                · rcases e20 G with r2_4|b2_4
                  · rcases e16 G with r1_8|b1_8
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 5787476166945 0 1 8 9 10 4 5 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_0 G r0_2))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 5787619821345 0 1 8 9 10 4 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_2 G r2_4) r2_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 113263740717345 0 1 8 7 6 11 10 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4) (r2_0 G r0_2))
                            · rcases e34 G with r3_10|b3_10
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 8131497199905 0 1 6 7 8 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 8122940819745 0 1 8 7 6 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_9 r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e2 G with r0_4|b0_4
                                    · exact Or.inl (fast9 3330219263265 0 1 10 3 2 7 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_7 r7_8 (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e26 G with r2_10|b2_10
                                      · rcases e50 G with r6_10|b6_10
                                        · exact Or.inl (fast9 6612224117025 0 1 8 5 4 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 76074450583585 0 1 9 11 10 6 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) b3_5 (b5_4 G) (b4_0 G b0_4))
                                      · exact Or.inr (fast10 94832938354465 0 1 6 9 11 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 76074485112865 0 1 9 11 10 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e9 G with r0_11|b0_11
                              · rcases e34 G with r3_10|b3_10
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 167619695281185 0 1 8 2 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e14 G with r1_6|b1_6
                                    · exact Or.inl (fast9 166061739631905 0 1 6 7 2 3 10 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_10 (r10_8 G r8_10) r8_11 (r11_0 G r0_11))
                                    · rcases e51 G with r6_11|b6_11
                                      · exact Or.inl (fast9 113263740225825 0 1 8 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e46 G with r5_10|b5_10
                                        · exact Or.inl (fast9 167139733800225 0 1 8 7 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_2 G r2_7) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                        · exact Or.inr (fast10 129968299343905 0 1 9 8 5 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 113613061783585 0 1 5 8 9 11 10 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) b3_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 176147469340705 0 1 9 8 5 4 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_0 G b0_11))
                            · exact Or.inr (fast10 113610645870625 0 1 5 8 9 11 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 88250717397025 0 1 8 9 11 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_3 G b3_11) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 109150268819745 0 1 10 9 8 11 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · exact Or.inr (fast10 70576608213025 0 1 9 11 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 70576926971425 0 1 9 11 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · rcases e49 G with r6_9|b6_9
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 74240237766945 0 1 10 11 8 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_7 G r7_8) (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
          · rcases e55 G with r7_11|b7_11
            · exact Or.inl (fast9 74184117979425 0 1 10 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
            · exact Or.inr (fast10 132149175473185 0 1 9 2 3 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 132148974149665 0 1 9 6 7 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
  · rcases e22 G with r2_6|b2_6
    · rcases e40 G with r4_10|b4_10
      · rcases e55 G with r7_11|b7_11
        · exact Or.inl (fast9 109150017161505 0 1 10 9 8 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
        · rcases e25 G with r2_9|b2_9
          · rcases e43 G with r5_7|b5_7
            · exact Or.inl (fast9 130396050489600 2 6 7 5 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9))
            · rcases e32 G with r3_8|b3_8
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 5939943213345 0 1 5 4 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e20 G with r2_4|b2_4
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 108881721461025 0 1 10 4 5 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 3878361000225 0 1 10 4 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 6005236733985 0 1 7 6 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_8 G r8_10) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 3597437789985 0 1 10 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e45 G with r5_9|b5_9
                                · exact Or.inl (fast9 3740922058785 0 1 10 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                · rcases e48 G with r6_8|b6_8
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 3330042796065 0 1 10 4 7 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) r4_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                    · rcases e42 G with r5_6|b5_6
                                      · exact Or.inl (fast9 3328705861665 0 1 10 4 5 6 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_6 r6_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 59734405650465 0 1 11 8 9 10 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_4 G r4_10) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e26 G with r2_10|b2_10
                                          · rcases e53 G with r7_9|b7_9
                                            · exact Or.inl (fast9 3815625495585 0 1 10 2 6 7 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                            · rcases e21 G with r2_5|b2_5
                                              · exact Or.inl (fast9 3813936502305 0 1 10 4 5 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                              · exact Or.inr (fast10 176073349699600 1 9 8 7 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_1 G b1_11))
                                          · exact Or.inr (fast10 167350458410785 0 1 9 8 7 3 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 3813936502305 0 1 10 4 5 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                    · exact Or.inr (fast10 226114312225 0 1 9 8 6 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_0 G b0_7))
                          · exact Or.inr (fast10 148658861412385 0 1 9 8 7 6 10 11 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) b3_5 (b5_0 G b0_5))
                      · exact Or.inr (fast10 158554464428065 0 1 9 8 7 6 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_3 G b3_11) (b3_0 G b0_3))
                  · exact Or.inr (fast10 105777807849505 0 1 9 8 7 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 105778478927905 0 1 9 8 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 105761299059745 0 1 9 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 132166086909985 0 1 9 8 7 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 224825796385 0 1 9 8 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_260 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (r8_10 : G.red 8 10) (b1_9 : G.blue 1 9) (b3_11 : G.blue 3 11) (b0_5 : G.blue 0 5) (b3_7 : G.blue 3 7) (r2_8 : G.red 2 8) (r9_10 : G.red 9 10) (r8_11 : G.red 8 11) (b1_10 : G.blue 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e55 G with r7_11|b7_11
  · rcases e44 G with r5_8|b5_8
    · rcases e23 G with r2_7|b2_7
      · rcases e12 G with r1_4|b1_4
        · exact Or.inl (fast9 129765998790945 0 1 4 5 8 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
        · rcases e48 G with r6_8|b6_8
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 148870281765120 2 3 4 5 8 9 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
            · rcases e27 G with r2_11|b2_11
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 130105299962145 0 1 5 8 9 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 76309498233345 0 2 7 11 10 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 94589197224225 0 1 6 7 11 10 8 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_5 G r5_8) (r5_2 G r2_5) (r2_0 G r0_2))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 111366222577920 2 5 4 9 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_2 G r2_8))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 163163779825920 2 5 4 10 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_10 (r10_8 G r8_10) (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_2 G r2_11))
                            · rcases e32 G with r3_8|b3_8
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 148868733864225 0 1 7 6 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 111340326232320 2 3 8 9 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 53220097427745 0 1 11 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e25 G with r2_9|b2_9
                                        · rcases e41 G with r4_11|b4_11
                                          · exact Or.inl (fast9 88551072203265 0 2 5 4 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                                          · rcases e11 G with r1_3|b1_3
                                            · exact Or.inl (fast9 9317226918945 0 1 3 2 7 6 9 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_9 r9_10 (r10_8 G r8_10) (r8_0 G r0_8))
                                            · rcases e33 G with r3_9|b3_9
                                              · exact Or.inl (fast9 132256622457345 0 2 3 9 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_0 G r0_8))
                                              · rcases e52 G with r7_8|b7_8
                                                · rcases e16 G with r1_8|b1_8
                                                  · exact Or.inl (fast9 113813747665185 0 1 8 6 7 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                                                  · rcases e42 G with r5_6|b5_6
                                                    · exact Or.inl (fast9 113839520612865 0 2 5 6 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                                    · exact Or.inr (fast10 130404388798480 1 7 6 5 4 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_1 G b1_8))
                                                · exact Or.inr (fast10 141172415229985 0 1 6 7 8 9 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                        · rcases e4 G with r0_6|b0_6
                                          · exact Or.inl (fast9 130105447821825 0 2 3 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                          · exact Or.inr (fast10 113458440328225 0 1 9 2 3 11 10 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 113912247242785 0 1 6 7 3 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_8 G) (b8_0 G b0_8))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e50 G with r6_10|b6_10
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 53285919654945 0 1 11 2 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 113613028196865 0 2 5 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 151141023895585 0 1 6 7 3 8 9 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 92938858749985 0 1 6 10 11 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_10 (b10_11 G) (b11_3 G b3_11) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 113475871854625 0 1 9 8 3 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 74218774024225 0 1 10 11 3 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                    · rcases e49 G with r6_9|b6_9
                      · rcases e32 G with r3_8|b3_8
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 94589188868385 0 1 6 7 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 95058766344705 0 2 3 8 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 73670122296865 0 1 10 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e50 G with r6_10|b6_10
                            · rcases e53 G with r7_9|b7_9
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 148458061181985 0 1 3 2 8 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_6 G r6_8) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 8132927435265 0 2 3 5 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 8132927619585 0 2 4 5 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e19 G with r1_11|b1_11
                                      · exact Or.inl (fast9 60909481362465 0 1 11 2 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 148804561013025 0 1 6 7 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                        · rcases e40 G with r4_10|b4_10
                                          · exact Or.inl (fast9 57207226171905 0 2 11 10 4 5 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                          · exact Or.inr (fast10 57176595204385 0 1 11 10 4 6 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_0 G b0_5))
                              · exact Or.inr (fast10 443801635105 0 1 4 6 7 9 8 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_0 G b0_5))
                            · exact Or.inr (fast10 113473181274145 0 1 9 8 3 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 226181535265 0 1 9 8 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e16 G with r1_8|b1_8
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 146524789016865 0 1 8 9 10 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
                            · exact Or.inr (fast10 111256910067745 0 1 9 6 10 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 289467430945 0 1 8 9 6 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 169531022870305 0 1 9 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 73669303428385 0 1 10 11 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · rcases e20 G with r2_4|b2_4
            · rcases e45 G with r5_9|b5_9
              · rcases e46 G with r5_10|b5_10
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 88468869423360 2 3 6 7 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 87987831965985 0 1 6 7 11 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 129766149784065 0 2 4 5 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 70803349047585 0 1 7 11 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 59734413019425 0 1 11 8 9 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 148668419416320 2 3 9 4 5 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) (r4_5 G) r5_8 r8_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                              · exact Or.inr (fast10 74109806006305 0 1 10 11 3 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 74247211405345 0 1 10 11 3 6 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 150858136317985 0 1 9 8 6 7 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
              · exact Or.inr (fast10 74321852649505 0 1 10 11 3 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
            · exact Or.inr (fast10 225043904545 0 1 9 8 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 73669303424545 0 1 10 11 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 169477098799120 1 9 8 5 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_1 G b1_10))
  · rcases e32 G with r3_8|b3_8
    · rcases e45 G with r5_9|b5_9
      · rcases e22 G with r2_6|b2_6
        · rcases e38 G with r4_8|b4_8
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 6970736347425 0 1 4 5 9 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_8 G r8_10) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e21 G with r2_5|b2_5
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 57552568518945 0 1 11 10 9 5 4 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_8 (r8_2 G r2_8) (r2_0 G r0_2))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 8124087148800 2 3 8 4 5 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e6 G with r0_8|b0_8
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 4756834033920 2 3 8 10 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 148859428020480 2 3 8 4 5 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_2 G r2_6))
                          · rcases e10 G with r1_2|b1_2
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 158707638289185 0 1 2 3 9 5 4 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 r8_11 (r11_0 G r0_11))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 148885046821665 0 1 2 4 5 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                  · exact Or.inr (fast10 108852819884065 0 1 10 7 6 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 129967197847585 0 1 9 8 7 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 129743859565345 0 1 2 3 7 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 130405208621185 0 5 4 6 7 10 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11) b1_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 94766182776865 0 1 9 3 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) b3_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 8124087148800 2 3 8 4 5 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_9 r9_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6))
                · exact Or.inr (fast10 129743792081185 0 1 4 6 7 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_5 (b5_0 G b0_5))
          · rcases e8 G with r0_10|b0_10
            · rcases e21 G with r2_5|b2_5
              · rcases e12 G with r1_4|b1_4
                · exact Or.inl (fast9 10475429651745 0 1 4 5 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                · rcases e49 G with r6_9|b6_9
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 10412446974465 0 2 5 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_8 G) r8_10 (r10_0 G r0_10))
                    · rcases e15 G with r1_7|b1_7
                      · exact Or.inl (fast9 10476297676065 0 1 7 6 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 150993877021185 0 2 3 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e42 G with r5_6|b5_6
                            · exact Or.inl (fast9 151076352295425 0 2 7 6 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 169477099782160 1 9 8 4 5 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_1 G b1_10))
                        · exact Or.inr (fast10 73669303424545 0 1 10 11 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 74184129052705 0 1 10 11 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 225328859425 0 1 9 8 4 6 7 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_0 G b0_5))
            · exact Or.inr (fast10 169550109048865 0 1 9 8 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 73668766557985 0 1 10 11 7 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · rcases e49 G with r6_9|b6_9
        · rcases e23 G with r2_7|b2_7
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 76293769005345 0 1 8 11 10 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
            · exact Or.inr (fast10 169541523308560 1 8 9 5 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_1 G b1_10))
          · exact Or.inr (fast10 73669303424545 0 1 10 11 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · rcases e20 G with r2_4|b2_4
          · rcases e23 G with r2_7|b2_7
            · rcases e8 G with r0_10|b0_10
              · rcases e44 G with r5_8|b5_8
                · rcases e48 G with r6_8|b6_8
                  · rcases e27 G with r2_11|b2_11
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 10475428668705 0 1 5 4 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 10476868273185 0 1 4 2 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 10475431867425 0 1 3 2 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 150651970651905 0 4 5 8 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 74218773041185 0 1 10 11 3 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 73669303428385 0 1 10 11 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 74321852649505 0 1 10 11 3 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                · exact Or.inr (fast10 74257428140065 0 1 10 11 3 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
              · exact Or.inr (fast10 169532933373985 0 1 9 5 4 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 73669303424545 0 1 10 11 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 105760695089185 0 1 9 6 7 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
    · exact Or.inr (fast10 105778478927905 0 1 9 8 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))

theorem b910_261 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (r3_4 : G.red 3 4) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (r1_11 : G.red 1 11) (b9_10 : G.blue 9 10) (r5_11 : G.red 5 11) (b6_8 : G.blue 6 8) (r2_11 : G.red 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e30 G with r3_6|b3_6
  · exact Or.inl (fast9 140738368526625 0 1 7 6 3 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
  · rcases e9 G with r0_11|b0_11
    · rcases e42 G with r5_6|b5_6
      · exact Or.inl (fast9 158330552481825 0 1 7 6 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
      · rcases e16 G with r1_8|b1_8
        · exact Or.inl (fast9 158617442875425 0 1 8 9 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
        · rcases e3 G with r0_5|b0_5
          · rcases e22 G with r2_6|b2_6
            · exact Or.inl (fast9 158330555688225 0 1 7 6 2 3 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_0 G r0_11))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 158605363279905 0 1 7 9 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
              · rcases e8 G with r0_10|b0_10
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 150633906066465 0 1 7 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e12 G with r1_4|b1_4
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 151066892255265 0 1 4 3 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 158836489143585 0 1 4 3 2 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 87961812629025 0 1 7 6 11 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 150633902860065 0 1 7 5 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 111341248979200 2 3 8 9 10 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_2 G b2_7))
                      · rcases e34 G with r3_10|b3_10
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 53364976407585 0 1 11 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 663660750625 0 1 4 5 6 3 2 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_7 b7_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 9458930578960 1 4 5 6 7 2 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                    · exact Or.inr (fast10 113905271906560 2 3 6 5 4 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7))
                · rcases e40 G with r4_10|b4_10
                  · rcases e11 G with r1_3|b1_3
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 158772061550625 0 1 3 4 5 9 8 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_0 G r0_11))
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 113251049812545 0 2 3 1 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 148708953307425 0 1 3 9 5 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · exact Or.inr (fast10 169752257385505 0 1 8 2 3 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 53137342171425 0 1 11 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 169841881265185 0 1 3 2 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 53137342171425 0 1 11 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e29 G with r3_5|b3_5
                        · rcases e31 G with r3_7|b3_7
                          · rcases e12 G with r1_4|b1_4
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 148435512805665 0 1 4 3 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                              · rcases e25 G with r2_9|b2_9
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 106141534340385 0 1 4 3 2 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 158742804448545 0 1 7 3 2 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 169614004191265 0 1 8 9 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 11283005531425 0 1 8 9 2 3 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 169841885642785 0 1 4 5 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 113547033452800 2 3 7 9 8 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_2 G b2_6))
                        · exact Or.inr (fast10 11009167816225 0 1 8 7 6 2 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 11009167812385 0 1 8 7 6 3 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_0 G b0_10))
          · rcases e26 G with r2_10|b2_10
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 158605363279905 0 1 7 9 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
              · rcases e18 G with r1_10|b1_10
                · rcases e41 G with r4_11|b4_11
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 3886953157665 0 1 10 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 158837294257185 0 1 7 2 3 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 158880243274785 0 1 7 2 3 4 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_9 r9_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 92786202837025 0 1 8 10 11 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 289250309665 0 1 8 9 7 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 148860691873825 0 1 8 6 7 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · rcases e57 G with r8_11|b8_11
                  · exact Or.inl (fast9 53137342171425 0 1 11 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 76293528420385 0 1 8 11 10 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 5785466271265 0 1 8 9 10 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · rcases e13 G with r1_5|b1_5
      · rcases e11 G with r1_3|b1_3
        · rcases e50 G with r6_10|b6_10
          · exact Or.inl (fast9 113252250109200 1 5 4 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 53364976407585 0 1 11 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e43 G with r5_7|b5_7
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 148435685882145 0 1 3 4 5 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 140739221928225 0 1 3 4 5 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e25 G with r2_9|b2_9
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 141179875506465 0 1 3 4 5 9 8 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_0 G r0_2))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 151045415384865 0 1 3 4 5 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 580630440225 0 1 7 5 4 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 52778864366625 0 1 11 2 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e26 G with r2_10|b2_10
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 370177181985 0 1 7 5 9 8 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 95146414909200 1 3 4 5 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_1 G r1_8))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 167127214663440 1 3 4 5 7 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_1 G r1_11))
                                        · rcases e29 G with r3_5|b3_5
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 167126359172880 1 7 6 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                                            · rcases e20 G with r2_4|b2_4
                                              · rcases e53 G with r7_9|b7_9
                                                · exact Or.inl (fast9 167332467271440 1 7 9 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 r7_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
                                                · exact Or.inr (fast10 186382085539105 0 1 8 3 2 6 7 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 11010559067425 0 1 8 3 2 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 185832620572705 0 1 8 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                  · rcases e16 G with r1_8|b1_8
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 94558809983265 0 1 7 5 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e14 G with r1_6|b1_6
                                        · exact Or.inl (fast9 589253928720 1 6 7 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) (r8_1 G r1_8))
                                        · rcases e29 G with r3_5|b3_5
                                          · rcases e46 G with r5_10|b5_10
                                            · exact Or.inl (fast9 111639089325840 1 3 4 5 10 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_1 G r1_8))
                                            · rcases e20 G with r2_4|b2_4
                                              · rcases e2 G with r0_4|b0_4
                                                · exact Or.inl (fast9 105840884942625 0 1 8 9 5 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_0 G r0_4))
                                                · exact Or.inr (fast10 8818702051105 0 1 6 7 8 3 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 9457576068385 0 1 6 3 2 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 9457573848865 0 1 6 4 5 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                    · rcases e29 G with r3_5|b3_5
                                      · rcases e3 G with r0_5|b0_5
                                        · rcases e44 G with r5_8|b5_8
                                          · rcases e33 G with r3_9|b3_9
                                            · rcases e40 G with r4_10|b4_10
                                              · exact Or.inl (fast9 113524585542945 0 1 3 9 2 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_2 G r2_9) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                              · rcases e42 G with r5_6|b5_6
                                                · exact Or.inl (fast9 550633896225 0 1 7 6 5 4 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                                · rcases e2 G with r0_4|b0_4
                                                  · exact Or.inl (fast9 434601821985 0 1 7 5 8 9 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_0 G r0_4))
                                                  · exact Or.inr (fast10 6611978044705 0 1 8 3 2 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 186243824515105 0 1 8 7 6 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 185830455212065 0 1 8 5 4 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 6611979027745 0 1 8 3 2 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 185832620572705 0 1 8 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 185828325602305 0 8 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 94558809983265 0 1 7 5 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 140738620184865 0 1 6 7 3 4 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
                              · exact Or.inr (fast10 186262044558625 0 1 6 3 2 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186033942057985 0 8 9 2 3 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186381263464225 0 1 8 7 6 3 2 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186398980195105 0 1 2 3 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e12 G with r1_4|b1_4
                · rcases e2 G with r0_4|b0_4
                  · rcases e17 G with r1_9|b1_9
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 88467745354785 0 1 3 2 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 123368649610785 0 1 9 8 3 2 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 94764163107105 0 1 9 5 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e10 G with r1_2|b1_2
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 105840884942625 0 1 8 9 5 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_2 G r2_11) (r2_3 G) r3_4 (r4_0 G r0_4))
                              · exact Or.inr (fast10 185832052375585 0 1 8 3 6 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 9940256703265 0 1 2 3 6 7 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (fast10 186042286538785 0 1 9 8 7 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 167495139010320 1 3 4 5 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_1 G r1_11))
                      · exact Or.inr (fast10 9458678916865 0 4 5 7 6 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 185852985763585 0 4 5 7 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186398732910625 0 1 4 5 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e24 G with r2_8|b2_8
          · rcases e23 G with r2_7|b2_7
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 167127497786640 1 5 4 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 57690007341345 0 1 11 10 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                · rcases e3 G with r0_5|b0_5
                  · rcases e39 G with r4_9|b4_9
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 516211233825 0 1 7 2 3 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                      · exact Or.inr (fast10 186397359419425 0 1 3 6 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186325681057825 0 1 3 6 7 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 9304319537185 0 1 3 6 7 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 186398728533025 0 1 3 2 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186390423811105 0 1 3 2 8 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186398983585825 0 1 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_262 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (r3_4 : G.red 3 4) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (r1_11 : G.red 1 11) (b9_10 : G.blue 9 10) (r5_11 : G.red 5 11) (b6_8 : G.blue 6 8) (b2_11 : G.blue 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e11 G with r1_3|b1_3
    · rcases e29 G with r3_5|b3_5
      · rcases e50 G with r6_10|b6_10
        · exact Or.inl (fast9 111051554195745 0 1 7 6 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
        · rcases e54 G with r7_10|b7_10
          · exact Or.inl (fast9 92359788824865 0 1 7 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 53137342171425 0 1 11 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
            · rcases e31 G with r3_7|b3_7
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 507620443425 0 1 7 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 87961809422625 0 1 7 6 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 129743186380065 0 1 7 3 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 123506088555105 0 2 3 8 9 1 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 129743454810705 0 2 3 7 1 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 106141532303985 0 2 3 4 5 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e13 G with r1_5|b1_5
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 113250780394065 0 2 3 7 1 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                    · rcases e53 G with r7_9|b7_9
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 370449791265 0 1 3 7 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 207325062945 0 1 9 7 6 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                                          · rcases e14 G with r1_6|b1_6
                                            · exact Or.inl (fast9 344728373025 0 1 6 7 9 5 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_4 (r4_0 G r0_4))
                                            · exact Or.inr (fast10 113292706661665 0 1 6 3 2 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_0 G b0_8))
                                      · exact Or.inr (fast10 186106679599360 2 3 8 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11))
                                  · exact Or.inr (fast10 3342649956385 0 1 10 7 6 4 5 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 7741229013025 0 1 5 4 6 7 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 3326329050145 0 1 10 2 3 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e8 G with r0_10|b0_10
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 150634543198785 0 2 3 1 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 150633906062625 0 1 7 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 105555420263025 0 2 3 4 5 11 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_1 G r1_11) r1_7 (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 111274190440225 0 1 9 8 10 11 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_5 G) b5_6 (b6_0 G b0_6))
                        · rcases e32 G with r3_8|b3_8
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 507687555105 0 1 7 6 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                            · exact Or.inr (fast10 169549571848225 0 1 9 8 7 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169558128228385 0 1 9 6 7 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 148667407313185 0 1 9 6 7 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
              · rcases e46 G with r5_10|b5_10
                · rcases e43 G with r5_7|b5_7
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 87961809422625 0 1 7 6 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e17 G with r1_9|b1_9
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 95146417861185 0 2 3 1 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 370177312545 0 1 7 5 9 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_4 (r4_0 G r0_4))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 207606089505 0 1 9 5 7 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_0 G r0_4))
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 74109665970465 0 1 10 11 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167127383552625 0 2 3 4 5 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e13 G with r1_5|b1_5
                                    · rcases e14 G with r1_6|b1_6
                                      · rcases e16 G with r1_8|b1_8
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 289496140065 0 1 8 9 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e10 G with r1_2|b1_2
                                            · rcases e39 G with r4_9|b4_9
                                              · exact Or.inl (fast9 413446670625 0 1 6 7 5 9 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_4 G r4_9) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e21 G with r2_5|b2_5
                                                · rcases e42 G with r5_6|b5_6
                                                  · rcases e55 G with r7_11|b7_11
                                                    · exact Or.inl (fast9 87962061211425 0 1 6 7 11 5 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_2 G r2_5) (r2_3 G) r3_4 (r4_0 G r0_4))
                                                    · rcases e44 G with r5_8|b5_8
                                                      · rcases e8 G with r0_10|b0_10
                                                        · exact Or.inl (fast9 150634794857025 0 2 3 1 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_0 G r0_10))
                                                        · exact Or.inr (fast10 169541233833985 0 8 9 4 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                                                      · exact Or.inr (fast10 186389826576640 2 3 6 7 8 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_2 G b2_11))
                                                  · exact Or.inr (fast10 176138594060545 0 8 9 4 5 6 7 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_0 G b0_11))
                                                · exact Or.inr (fast10 185828325602305 0 8 3 2 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                                            · exact Or.inr (fast10 186398980195105 0 1 2 3 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 186381833884705 0 1 8 2 3 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186398946645025 0 1 6 2 3 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 185819699901985 0 1 5 4 6 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 74330717316385 0 1 10 11 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 94560305820225 0 2 3 1 11 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 150857941280545 0 1 9 8 7 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                  · exact Or.inr (fast10 186398196179200 2 3 7 5 4 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                · exact Or.inr (fast10 184207731400960 2 3 7 6 4 5 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_2 G b2_11))
      · exact Or.inr (fast10 186398983594240 2 3 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
    · rcases e4 G with r0_6|b0_6
      · exact Or.inl (fast9 105555420263025 0 2 3 4 5 11 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_1 G r1_11) r1_7 (r7_6 G) (r6_0 G r0_6))
      · exact Or.inr (fast10 95075979768865 0 1 3 2 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
  · rcases e11 G with r1_3|b1_3
    · rcases e43 G with r5_7|b5_7
      · rcases e1 G with r0_3|b0_3
        · rcases e50 G with r6_10|b6_10
          · exact Or.inl (fast9 111051554721825 0 1 7 6 10 11 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
          · rcases e16 G with r1_8|b1_8
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 436097528385 0 2 3 1 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e29 G with r3_5|b3_5
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 289496143905 0 1 8 9 5 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 151066892055105 0 2 3 1 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 87961809422625 0 1 7 6 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 92359788824865 0 1 7 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 132229164456225 0 1 8 9 3 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_5 r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                            · rcases e20 G with r2_4|b2_4
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 289381308705 0 1 8 9 3 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 507616004385 0 1 7 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 169614248146945 0 4 8 9 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 654451159665 0 2 3 4 5 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e13 G with r1_5|b1_5
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 113537465747745 0 1 8 9 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 111778788950785 0 4 2 3 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 11649934427425 0 1 5 4 2 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 169759706609665 0 4 6 7 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 113286644385025 0 4 5 3 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
            · rcases e30 G with r3_6|b3_6
              · rcases e21 G with r2_5|b2_5
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 129743789766945 0 1 3 6 7 10 11 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5) (r2_0 G r0_2))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 88468545898785 0 1 7 5 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 94558809983265 0 1 7 5 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 52778827606305 0 1 11 5 4 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                            · exact Or.inr (fast10 150922550970145 0 1 8 9 6 7 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                        · exact Or.inr (fast10 111063636543265 0 1 8 6 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 132229309814305 0 1 8 9 3 2 11 10 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_0 G b0_4))
                · exact Or.inr (fast10 129756424701985 0 1 8 7 6 10 11 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) b2_5 (b5_4 G) (b4_0 G b0_4))
              · exact Or.inr (fast10 111338588899105 0 1 8 9 10 11 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_0 G b0_4))
        · exact Or.inr (fast10 76310983090945 0 3 2 11 10 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
      · rcases e30 G with r3_6|b3_6
        · rcases e10 G with r1_2|b1_2
          · rcases e1 G with r0_3|b0_3
            · rcases e18 G with r1_10|b1_10
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 589290688545 0 1 7 6 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e31 G with r3_7|b3_7
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 73667418945825 0 1 10 11 5 4 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
                    · exact Or.inr (fast10 132603981202945 0 4 5 7 6 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 132603897337345 0 4 5 7 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
              · rcases e32 G with r3_8|b3_8
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 550635985185 0 1 7 6 3 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                  · exact Or.inr (fast10 74081870939425 0 1 10 11 2 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 73699501434145 0 1 10 11 2 3 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 75894347145985 0 3 2 11 10 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 75894347137825 0 1 2 11 10 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 186398952136960 2 3 6 4 5 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
    · exact Or.inr (fast10 94590363907105 0 1 3 2 11 10 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))

theorem b910_263 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (r3_4 : G.red 3 4) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (r1_11 : G.red 1 11) (b9_10 : G.blue 9 10) (b5_11 : G.blue 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e31 G with r3_7|b3_7
  · rcases e16 G with r1_8|b1_8
    · rcases e26 G with r2_10|b2_10
      · exact Or.inl (fast9 167340520335120 1 8 9 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_1 G r1_11))
      · rcases e35 G with r3_11|b3_11
        · rcases e2 G with r0_4|b0_4
          · exact Or.inl (fast9 507888874065 0 2 3 7 1 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
          · rcases e14 G with r1_6|b1_6
            · rcases e17 G with r1_9|b1_9
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 129948535064865 0 1 9 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 130030140164385 0 1 8 9 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 289915959585 0 1 8 9 5 4 3 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_2 G r2_7) (r2_0 G r0_2))
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 589542346785 0 1 6 7 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · exact Or.inr (fast10 76529743824385 0 4 5 11 10 2 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) b2_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 148667417362465 0 1 9 6 7 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 148868995612705 0 1 6 7 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 64426493681920 2 3 11 5 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_2 G b2_10))
    · rcases e7 G with r0_9|b0_9
      · rcases e2 G with r0_4|b0_4
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 507972760065 0 2 3 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 57793088808225 0 1 11 10 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
            · rcases e35 G with r3_11|b3_11
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 507620443425 0 1 7 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                · rcases e37 G with r4_7|b4_7
                  · rcases e33 G with r3_9|b3_9
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 129743182924065 0 1 7 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 57176299637025 0 1 11 10 6 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 92978266202145 0 1 7 10 11 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 53122460762145 0 1 11 3 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 443192477985 0 1 7 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 129755433747745 0 1 8 3 2 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 169549580673280 2 3 9 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e8 G with r0_10|b0_10
                      · rcases e33 G with r3_9|b3_9
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 88468550664225 0 1 7 3 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 150634789814385 0 5 4 3 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) (r7_1 G r1_7) r1_11 (r11_10 G) (r10_0 G r0_10))
                            · exact Or.inr (fast10 76293780078625 0 1 8 11 10 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 150883618136320 2 3 9 6 7 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                      · exact Or.inr (fast10 169614256832545 0 1 8 9 6 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 132603950997760 2 3 6 7 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
              · exact Or.inr (fast10 64426493681920 2 3 11 5 4 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_2 G b2_10))
        · exact Or.inr (fast10 148860439232545 0 1 8 7 6 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 151334338035745 0 1 8 7 6 4 5 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
  · rcases e26 G with r2_10|b2_10
    · rcases e24 G with r2_8|b2_8
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 167495139010320 1 3 4 5 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_1 G r1_11))
        · rcases e2 G with r0_4|b0_4
          · exact Or.inl (fast9 57681419765025 0 1 11 10 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
          · exact Or.inr (fast10 148847554342945 0 1 3 7 6 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 132603699339520 2 3 7 6 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
    · exact Or.inr (fast10 169686482755840 2 3 7 8 9 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))

theorem b910_264 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (r3_4 : G.red 3 4) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (b1_11 : G.blue 1 11) (r0_3 : G.red 0 3) (r2_5 : G.red 2 5) (b6_8 : G.blue 6 8) (r5_10 : G.red 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e51 G with r6_11|b6_11
  · exact Or.inl (fast9 94558879782945 0 1 7 6 11 10 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
  · rcases e55 G with r7_11|b7_11
    · exact Or.inl (fast9 75867114408225 0 1 7 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
    · rcases e50 G with r6_10|b6_10
      · exact Or.inl (fast9 5498437339425 0 1 7 6 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
      · rcases e7 G with r0_9|b0_9
        · rcases e25 G with r2_9|b2_9
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 130395212624385 0 2 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 5017332774945 0 1 7 10 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 619353372705 0 1 7 6 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
                · rcases e2 G with r0_4|b0_4
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 481917752865 0 1 7 6 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e27 G with r2_11|b2_11
                        · exact Or.inl (fast9 111639089325825 0 3 4 5 10 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 130330787853345 0 1 3 2 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 589223450145 0 1 7 4 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 7185485805345 0 1 3 4 5 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_10 (r10_2 G r2_10) r2_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 169906276737280 2 3 6 5 4 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e12 G with r1_4|b1_4
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 277182030705 0 3 2 9 5 4 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_7 (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 95212881851425 0 1 3 2 11 10 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                              · exact Or.inr (fast10 75894095487760 1 3 2 11 10 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_1 G b1_4))
                            · exact Or.inr (fast10 87988724380705 0 1 3 2 11 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 94558813197345 0 1 7 2 11 10 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                          · exact Or.inr (fast10 57837506033185 0 1 11 10 7 2 3 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 3951374591265 0 1 10 5 2 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_2 G r2_5) (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e53 G with r7_9|b7_9
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 113593304036385 0 1 3 2 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 5773248137505 0 1 7 9 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 r9_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 62236055852065 0 1 11 2 3 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 186326473580800 2 3 6 5 4 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_2 G b2_11))
                              · exact Or.inr (fast10 88005616940065 0 1 3 2 11 7 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_0 G b0_8))
                          · rcases e29 G with r3_5|b3_5
                            · rcases e38 G with r4_8|b4_8
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 653645014305 0 1 7 5 2 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 74330187169825 0 1 10 11 7 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 73710355178785 0 1 10 11 2 3 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 73710387619105 0 1 10 11 2 3 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 57682897272865 0 1 11 10 7 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
          · rcases e29 G with r3_5|b3_5
            · rcases e34 G with r3_10|b3_10
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 130395212624385 0 2 3 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                · rcases e31 G with r3_7|b3_7
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 149053356655905 0 1 7 3 2 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 653647103265 0 1 7 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 113868986664225 0 1 7 3 2 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_0 G r0_9))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e2 G with r0_4|b0_4
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 581239321185 0 2 3 6 7 1 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 507620443425 0 1 7 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 148434881955105 0 1 7 3 2 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                    · rcases e35 G with r3_11|b3_11
                                      · exact Or.inl (fast9 113250578487585 0 1 7 6 3 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_0 G r0_2))
                                      · rcases e13 G with r1_5|b1_5
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 653714806305 0 1 7 6 3 2 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e40 G with r4_10|b4_10
                                            · exact Or.inl (fast9 8796973389345 0 1 7 6 3 2 5 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                            · exact Or.inr (fast10 60100643856640 2 3 11 7 6 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
                                        · exact Or.inr (fast10 176430078203920 1 5 4 6 7 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_1 G b1_11))
                              · rcases e11 G with r1_3|b1_3
                                · rcases e35 G with r3_11|b3_11
                                  · exact Or.inl (fast9 113250578487585 0 1 7 6 3 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 53221238916385 0 1 11 3 2 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                · exact Or.inr (fast10 148803588600865 0 1 3 2 9 8 10 11 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_0 G b0_4))
                            · exact Or.inr (fast10 53147949663265 0 1 11 2 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_2 G b2_11) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e2 G with r0_4|b0_4
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 113250511963425 0 1 7 3 2 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                              · rcases e13 G with r1_5|b1_5
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 148434881955105 0 1 7 3 2 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                  · rcases e43 G with r5_7|b5_7
                                    · rcases e24 G with r2_8|b2_8
                                      · exact Or.inl (fast9 507620443425 0 1 7 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e16 G with r1_8|b1_8
                                        · exact Or.inl (fast9 654451159665 0 2 3 4 5 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e47 G with r5_11|b5_11
                                          · rcases e22 G with r2_6|b2_6
                                            · exact Or.inl (fast9 75868318755105 0 1 5 11 10 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                            · rcases e42 G with r5_6|b5_6
                                              · exact Or.inl (fast9 113250575354145 0 1 7 6 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e40 G with r4_10|b4_10
                                                · exact Or.inl (fast9 131942207538465 0 1 7 3 2 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 186032322008080 1 8 9 2 3 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                                          · rcases e5 G with r0_7|b0_7
                                            · rcases e9 G with r0_11|b0_11
                                              · rcases e22 G with r2_6|b2_6
                                                · exact Or.inl (fast9 167127465096225 0 1 5 2 6 7 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                · rcases e37 G with r4_7|b4_7
                                                  · exact Or.inl (fast9 167126580352545 0 1 7 4 3 2 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_0 G r0_11))
                                                  · exact Or.inr (fast10 176138598503440 1 8 9 2 3 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_1 G b1_11))
                                              · exact Or.inr (fast10 176209750680865 0 1 8 9 2 3 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                                            · exact Or.inr (fast10 105568842057505 0 1 8 4 5 11 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_2 G b2_11) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 132668911264000 2 3 6 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                                · exact Or.inr (fast10 186332930594320 1 5 4 6 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 53366126962465 0 1 11 7 6 3 2 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                          · exact Or.inr (fast10 53292032415265 0 1 11 6 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e43 G with r5_7|b5_7
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 149053354566945 0 1 7 5 2 3 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e8 G with r0_10|b0_10
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 150633902990625 0 1 7 5 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e10 G with r1_2|b1_2
                                · rcases e30 G with r3_6|b3_6
                                  · exact Or.inl (fast9 654536885025 0 1 2 3 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 619323024705 0 6 7 1 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 57610980067105 0 1 11 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e9 G with r0_11|b0_11
                                    · exact Or.inl (fast9 167126577280545 0 1 7 5 4 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 186334304027425 0 1 2 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 140769007059745 0 1 2 3 7 6 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 b8_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 64361494243105 0 1 11 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e42 G with r5_6|b5_6
                              · rcases e47 G with r5_11|b5_11
                                · exact Or.inl (fast9 113250575354145 0 1 7 6 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 132668123848960 2 3 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                              · exact Or.inr (fast10 113611424538880 2 3 7 8 9 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                            · exact Or.inr (fast10 53284784637985 0 1 11 6 7 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 149160829722880 2 3 7 5 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
                    · exact Or.inr (fast10 76593066615040 2 3 7 11 10 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
              · rcases e6 G with r0_8|b0_8
                · rcases e12 G with r1_4|b1_4
                  · rcases e43 G with r5_7|b5_7
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 620463605025 0 1 4 3 2 6 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 590112571425 0 1 4 3 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 653645014305 0 1 7 5 2 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e4 G with r0_6|b0_6
                              · rcases e47 G with r5_11|b5_11
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 148472730961185 0 1 4 3 2 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                                  · rcases e24 G with r2_8|b2_8
                                    · exact Or.inl (fast9 653644883745 0 1 7 5 4 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 589256742465 0 6 7 1 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_3 (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e13 G with r1_5|b1_5
                                        · rcases e2 G with r0_4|b0_4
                                          · rcases e8 G with r0_10|b0_10
                                            · rcases e27 G with r2_11|b2_11
                                              · exact Or.inl (fast9 105555422299425 0 1 4 3 2 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_5 G r5_11) r5_7 (r7_6 G) (r6_0 G r0_6))
                                              · rcases e5 G with r0_7|b0_7
                                                · rcases e59 G with r9_11|b9_11
                                                  · exact Or.inl (fast9 151114135848225 0 1 4 3 2 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                                  · rcases e42 G with r5_6|b5_6
                                                    · rcases e32 G with r3_8|b3_8
                                                      · exact Or.inl (fast9 436349386785 0 1 4 3 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_0 G r0_7))
                                                      · rcases e35 G with r3_11|b3_11
                                                        · exact Or.inl (fast9 94560557678625 0 1 4 3 11 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_7 G) (r7_0 G r0_7))
                                                        · rcases e26 G with r2_10|b2_10
                                                          · exact Or.inl (fast9 6599627457825 0 1 4 3 2 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_5 G r5_10) r5_6 (r6_7 G) (r7_0 G r0_7))
                                                          · rcases e9 G with r0_11|b0_11
                                                            · rcases e23 G with r2_7|b2_7
                                                              · exact Or.inl (fast9 590028686625 0 1 4 3 2 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_7 (r7_5 G r5_7) r5_9 (r9_8 G) (r8_0 G r0_8))
                                                              · rcases e44 G with r5_8|b5_8
                                                                · rcases e58 G with r9_10|b9_10
                                                                  · exact Or.inl (fast9 10475431740705 0 1 4 3 2 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_5 r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                                                                  · exact Or.inr (fast10 186398443709200 1 3 2 7 6 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11))
                                                                · exact Or.inr (fast10 176575860843280 1 3 2 7 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_1 G b1_11))
                                                            · exact Or.inr (fast10 186197401941025 0 1 3 2 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 176220771066640 1 3 2 9 8 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_1 G b1_11))
                                                · exact Or.inr (fast10 167570917307425 0 1 3 2 6 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 169769403692065 0 1 3 2 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 131981745206305 0 1 3 2 6 7 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 113285477770000 1 3 2 6 7 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))
                                · exact Or.inr (fast10 109578917781760 2 3 10 6 7 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9))
                              · exact Or.inr (fast10 57690169103905 0 1 11 10 3 2 9 8 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 53292032415265 0 1 11 6 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 74395367645440 2 3 10 11 6 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_2 G b2_9))
                  · exact Or.inr (fast10 186252381030160 1 4 6 7 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
                · exact Or.inr (fast10 60036210522145 0 1 11 7 6 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
            · exact Or.inr (fast10 132668942721280 2 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
        · rcases e24 G with r2_8|b2_8
          · rcases e43 G with r5_7|b5_7
            · rcases e26 G with r2_10|b2_10
              · rcases e13 G with r1_5|b1_5
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 92801361549345 0 1 5 10 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 113546053589025 0 1 5 9 8 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                    · rcases e35 G with r3_11|b3_11
                      · exact Or.inl (fast9 148730425677345 0 1 5 9 8 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 434604905505 0 1 7 2 8 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                        · exact Or.inr (fast10 62300228699425 0 1 11 3 2 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 132668942712865 0 1 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e30 G with r3_6|b3_6
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 507686967585 0 1 7 6 3 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_0 G r0_2))
                  · exact Or.inr (fast10 60100635035425 0 1 11 7 6 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 62299658282785 0 1 11 7 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 57902693220385 0 1 11 10 6 4 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e29 G with r3_5|b3_5
            · rcases e30 G with r3_6|b3_6
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 113250578487585 0 1 7 6 3 11 10 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_2 G r2_5) (r2_0 G r0_2))
                · rcases e18 G with r1_10|b1_10
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 7697999671905 0 2 3 6 7 1 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 3300267493665 0 1 10 5 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 53285915084065 0 1 11 3 2 8 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                  · exact Or.inr (fast10 109578909939745 0 1 10 6 7 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e54 G with r7_10|b7_10
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 92359788824865 0 1 7 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 53502512822305 0 1 11 5 4 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 57901896988705 0 1 11 10 7 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 53502481365025 0 1 11 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_265 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (r3_4 : G.red 3 4) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (b1_11 : G.blue 1 11) (r0_3 : G.red 0 3) (r2_5 : G.red 2 5) (b6_8 : G.blue 6 8) (b5_10 : G.blue 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · rcases e5 G with r0_7|b0_7
    · rcases e10 G with r1_2|b1_2
      · rcases e57 G with r8_11|b8_11
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 123517223830305 0 1 2 5 9 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 130396364735025 0 2 1 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
            · rcases e54 G with r7_10|b7_10
              · exact Or.inl (fast9 132313182634785 0 1 2 5 9 8 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
              · rcases e55 G with r7_11|b7_11
                · exact Or.inl (fast9 70803348559905 0 1 7 11 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                · rcases e2 G with r0_4|b0_4
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74101078136865 0 1 10 11 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 132310766752545 0 1 2 5 9 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 588955145265 0 7 1 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_1 G r1_7) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 70802543776545 0 1 2 11 8 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                          · exact Or.inr (fast10 109515089397025 0 1 10 3 2 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 62016200507425 0 1 11 7 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
        · rcases e50 G with r6_10|b6_10
          · rcases e59 G with r9_11|b9_11
            · exact Or.inl (fast9 113595849376545 0 1 2 5 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 r5_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
            · rcases e41 G with r4_11|b4_11
              · exact Or.inl (fast9 113252248142625 0 1 2 3 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 113252251226625 0 2 5 4 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                · rcases e23 G with r2_7|b2_7
                  · rcases e47 G with r5_11|b5_11
                    · exact Or.inl (fast9 130362013385505 0 1 2 7 6 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 5498438456865 0 1 7 6 10 2 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_2 G r2_10) r2_5 (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                      · exact Or.inr (fast10 64069765177600 2 3 11 9 8 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10))
                  · exact Or.inr (fast10 59956289347840 2 3 11 4 5 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
          · rcases e37 G with r4_7|b4_7
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 290184525345 0 1 8 9 5 2 3 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_4 r4_7 (r7_0 G r0_7))
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 436215497505 0 1 2 3 8 9 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_0 G r0_7))
                · rcases e27 G with r2_11|b2_11
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 76278627078945 0 1 2 11 10 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 70988922815265 0 1 2 11 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 76486397068065 0 1 2 11 10 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 589223450145 0 1 7 4 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_3 G r3_4) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 619356579105 0 1 7 6 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 57217677432865 0 1 11 10 5 4 6 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_0 G b0_8))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 619323024705 0 6 7 1 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 113262759331105 0 1 8 3 2 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 588955145265 0 7 1 2 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_1 G r1_7) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (fast10 57838048509985 0 1 11 10 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
      · rcases e32 G with r3_8|b3_8
        · rcases e37 G with r4_7|b4_7
          · exact Or.inl (fast9 653645870625 0 1 7 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e35 G with r3_11|b3_11
            · rcases e25 G with r2_9|b2_9
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 111670022141985 0 1 7 6 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                · rcases e42 G with r5_6|b5_6
                  · exact Or.inl (fast9 653712717345 0 1 7 6 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 88580286342945 0 1 7 6 11 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_9 (r9_0 G r0_9))
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 92978265745185 0 1 7 10 11 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_9 (r9_0 G r0_9))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 589290296865 0 1 7 6 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 73705941653025 0 1 10 11 3 2 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_0 G r0_8))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 619356579105 0 1 7 6 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                  · rcases e17 G with r1_9|b1_9
                                    · exact Or.inl (fast9 509226591105 0 3 2 5 4 8 9 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_0 G r0_7))
                                    · exact Or.inr (fast10 9523359527440 1 2 3 6 7 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                                · exact Or.inr (fast10 444624093985 0 1 2 3 6 9 8 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 185844653044240 1 2 3 6 7 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 57838048509985 0 1 11 10 5 4 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
              · exact Or.inr (fast10 186042506740240 1 2 9 8 6 7 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 444803068545 0 2 3 4 5 9 8 1 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_0 G r0_7))
              · exact Or.inr (fast10 75911808889360 1 2 3 11 10 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_1 G b1_8))
        · exact Or.inr (fast10 185836096664080 1 2 3 8 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_1 G b1_11))
    · exact Or.inr (fast10 57765822595105 0 1 11 10 5 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
  · exact Or.inr (fast10 57902724677665 0 1 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_266 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (r3_4 : G.red 3 4) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (b1_11 : G.blue 1 11) (r0_3 : G.red 0 3) (b2_5 : G.blue 2 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e11 G with r1_3|b1_3
  · rcases e34 G with r3_10|b3_10
    · rcases e3 G with r0_5|b0_5
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 434672013345 0 1 7 6 8 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
        · rcases e35 G with r3_11|b3_11
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 111051556810785 0 1 7 6 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) (r5_0 G r0_5))
            · rcases e2 G with r0_4|b0_4
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 92865791864865 0 1 3 10 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 94558882394145 0 1 7 6 11 10 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) (r5_0 G r0_5))
                  · rcases e12 G with r1_4|b1_4
                    · rcases e24 G with r2_8|b2_8
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 111566070696225 0 1 4 3 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                        · rcases e31 G with r3_7|b3_7
                          · exact Or.inl (fast9 507620443425 0 1 7 3 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 113611425521920 2 3 7 8 9 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 92978266202145 0 1 7 10 11 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e6 G with r0_8|b0_8
                            · rcases e31 G with r3_7|b3_7
                              · exact Or.inl (fast9 589492007505 0 2 3 7 1 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 92866733482240 2 3 7 10 11 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                            · exact Or.inr (fast10 57219006007585 0 1 11 10 7 6 4 5 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 57900545738785 0 1 11 10 6 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 507687555105 0 1 7 6 3 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                        · exact Or.inr (fast10 185845251462160 1 4 5 2 3 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 185853807842320 1 4 5 2 3 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_1 G b1_11))
              · rcases e24 G with r2_8|b2_8
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 516208019745 0 1 7 3 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · exact Or.inr (fast10 57176309266465 0 1 11 10 6 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 57206374008865 0 1 11 10 6 7 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_2 G b2_8) b2_5 (b5_4 G) (b4_0 G b0_4))
          · rcases e6 G with r0_8|b0_8
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 589760442945 0 2 3 1 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (fast10 57610672349440 2 3 11 10 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5))
            · exact Or.inr (fast10 52822064710945 0 1 11 3 2 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_3 G b3_11) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
      · rcases e58 G with r9_10|b9_10
        · rcases e30 G with r3_6|b3_6
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 8109709101345 0 1 7 4 5 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 57610672341025 0 1 11 10 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 57197818054945 0 1 11 10 8 7 6 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_0 G b0_5))
        · exact Or.inr (fast10 57545996173345 0 1 11 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · rcases e6 G with r0_8|b0_8
      · rcases e4 G with r0_6|b0_6
        · exact Or.inl (fast9 589257134145 0 6 7 1 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
        · rcases e37 G with r4_7|b4_7
          · exact Or.inl (fast9 589760442945 0 2 3 1 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
          · exact Or.inr (fast10 57177196221985 0 1 11 10 3 2 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
      · rcases e59 G with r9_11|b9_11
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 132353717713185 0 1 3 4 5 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
          · exact Or.inr (fast10 57220111205665 0 1 11 10 2 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_2 G b2_10) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
        · exact Or.inr (fast10 74038670598400 2 3 10 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
  · exact Or.inr (fast10 185853809074960 1 3 2 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_1 G b1_11))

theorem b910_267 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (r3_4 : G.red 3 4) (b6_9 : G.blue 6 9) (b7_8 : G.blue 7 8) (b1_11 : G.blue 1 11) (b0_3 : G.blue 0 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · rcases e46 G with r5_10|b5_10
    · rcases e23 G with r2_7|b2_7
      · rcases e25 G with r2_9|b2_9
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 94558879779105 0 1 7 6 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 434671487265 0 1 7 6 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
            · rcases e3 G with r0_5|b0_5
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 132311577265185 0 1 7 2 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                · rcases e21 G with r2_5|b2_5
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 5498437339425 0 1 7 6 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e30 G with r3_6|b3_6
                        · exact Or.inl (fast9 550635985185 0 1 7 6 3 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 75867114408225 0 1 7 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                          · rcases e39 G with r4_9|b4_9
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 516211233825 0 1 7 2 3 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 550638150945 0 1 7 6 2 3 4 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 r4_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                · exact Or.inr (fast10 57196220492065 0 1 11 10 8 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                            · rcases e22 G with r2_6|b2_6
                              · rcases e12 G with r1_4|b1_4
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 132375196664865 0 1 4 2 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 167559566656545 0 1 4 2 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e13 G with r1_5|b1_5
                                        · rcases e32 G with r3_8|b3_8
                                          · exact Or.inl (fast9 370182485025 0 1 7 2 9 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_9 (r9_8 G) (r8_3 G r3_8) r3_4 (r4_5 G) (r5_0 G r0_5))
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 436349318160 1 4 3 2 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_1 G r1_7))
                                            · exact Or.inr (fast10 53366133071905 0 1 11 7 6 5 4 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                                        · exact Or.inr (fast10 186197405335585 0 1 5 4 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 53293112273185 0 1 11 7 6 4 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 130041023537185 0 1 4 9 8 10 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_3 G b3_6) (b3_0 G b0_3))
                              · exact Or.inr (fast10 57608531061025 0 1 11 10 8 9 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 57197808101665 0 1 11 10 8 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 52795189733665 0 1 11 8 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
              · rcases e58 G with r9_10|b9_10
                · rcases e27 G with r2_11|b2_11
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 148847197423905 0 1 7 4 5 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · exact Or.inr (fast10 57610672341025 0 1 11 10 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 75894096470785 0 3 2 11 10 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 57545996173345 0 1 11 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 57747563391265 0 1 11 10 8 7 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 57610661308705 0 1 11 10 8 9 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
    · rcases e25 G with r2_9|b2_9
      · rcases e32 G with r3_8|b3_8
        · rcases e23 G with r2_7|b2_7
          · rcases e20 G with r2_4|b2_4
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 653646984225 0 1 7 2 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 57902724677665 0 1 11 10 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 57197808101665 0 1 11 10 8 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 57176875247905 0 1 11 10 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
        · exact Or.inr (fast10 57215529951265 0 1 11 10 5 4 6 7 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_0 G b0_3))
      · exact Or.inr (fast10 57724483578145 0 1 11 10 5 4 6 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
  · exact Or.inr (fast10 57197817536545 0 1 11 10 8 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))

theorem b910_268 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (r6_11 : G.red 6 11) (b4_11 : G.blue 4 11) (b5_10 : G.blue 5 10) (r0_9 : G.red 0 9) (b4_10 : G.blue 4 10) (b3_10 : G.blue 3 10) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e57 G with r8_11|b8_11
  · rcases e11 G with r1_3|b1_3
    · exact Or.inl (fast9 123799580193825 0 1 3 2 7 6 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
    · rcases e2 G with r0_4|b0_4
      · exact Or.inl (fast9 88468617756705 0 1 7 6 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
      · rcases e22 G with r2_6|b2_6
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 88468617169185 0 1 7 6 11 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_0 G r0_2))
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 88468608813345 0 1 7 6 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
            · rcases e16 G with r1_8|b1_8
              · rcases e5 G with r0_7|b0_7
                · rcases e55 G with r7_11|b7_11
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74103620896545 0 1 10 11 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 70803348556065 0 1 7 11 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 92866739177505 0 1 7 10 11 8 9 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) r2_6 (r6_0 G r0_6))
                          · rcases e48 G with r6_8|b6_8
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 106206874063905 0 1 7 2 3 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 516358997025 0 1 7 2 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                · rcases e42 G with r5_6|b5_6
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 123799836229665 0 1 4 5 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                    · rcases e3 G with r0_5|b0_5
                                      · rcases e26 G with r2_10|b2_10
                                        · exact Or.inl (fast9 111704432182305 0 1 7 2 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_0 G r0_9))
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 113821800728865 0 1 7 6 8 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 r8_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                                          · rcases e31 G with r3_7|b3_7
                                            · exact Or.inl (fast9 580736009505 0 1 7 3 2 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                            · rcases e6 G with r0_8|b0_8
                                              · rcases e47 G with r5_11|b5_11
                                                · exact Or.inl (fast9 141180751840545 0 1 7 6 2 9 8 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                                · exact Or.inr (fast10 113252002051105 0 1 3 2 5 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 9459498038305 0 1 3 2 4 6 7 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 6895446863905 0 1 3 9 8 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 167127753045025 0 1 3 2 5 6 7 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                            · exact Or.inr (fast10 9094435581985 0 1 3 9 8 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 3659488913185 0 1 10 8 9 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 129744676467745 0 1 3 2 5 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                · exact Or.inr (fast10 129745213207585 0 1 3 2 5 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 167413538248225 0 1 8 9 3 2 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
        · rcases e43 G with r5_7|b5_7
          · rcases e16 G with r1_8|b1_8
            · rcases e49 G with r6_9|b6_9
              · rcases e35 G with r3_11|b3_11
                · exact Or.inl (fast9 123515479034145 0 1 7 5 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 74218736716065 0 1 10 11 6 7 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 132311572023585 0 1 7 5 9 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 88468608813345 0 1 7 6 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 71001807716385 0 1 8 11 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 3661862954785 0 1 10 8 9 3 2 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                          · exact Or.inr (fast10 3659457455905 0 1 10 8 9 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 10412695893025 0 1 3 2 6 7 9 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_0 G b0_4))
              · exact Or.inr (fast10 9238568645665 0 1 3 2 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 88468608813345 0 1 7 6 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
              · rcases e8 G with r0_10|b0_10
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 151076285187105 0 1 7 2 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 167413538248225 0 1 8 9 3 2 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                · exact Or.inr (fast10 11283006510625 0 1 8 9 3 2 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 167127469929505 0 1 3 2 6 7 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
  · rcases e21 G with r2_5|b2_5
    · rcases e18 G with r1_10|b1_10
      · exact Or.inl (fast9 74287457240865 0 1 10 11 6 7 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) r2_5 r5_9 (r9_0 G r0_9))
      · rcases e58 G with r9_10|b9_10
        · exact Or.inl (fast9 95039917132065 0 1 7 6 11 10 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) (r5_2 G r2_5) (r2_0 G r0_2))
        · rcases e27 G with r2_11|b2_11
          · rcases e24 G with r2_8|b2_8
            · rcases e47 G with r5_11|b5_11
              · exact Or.inl (fast9 88614643959585 0 1 7 6 11 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_2 G r2_5) r2_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e5 G with r0_7|b0_7
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 123491454223905 0 1 4 5 9 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 88550220498465 0 1 7 6 11 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e43 G with r5_7|b5_7
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150634019972385 0 1 7 5 2 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 88581393626145 0 1 3 2 11 6 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 619356575265 0 1 7 6 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 134793260250145 0 1 3 2 4 5 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 132604236070945 0 1 4 6 7 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 95177356085025 0 1 7 6 11 10 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) r2_5 r5_9 (r9_0 G r0_9))
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 123444208338465 0 1 5 9 8 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 9457605306145 0 1 5 4 6 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 6161252442145 0 1 4 5 10 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) b3_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 109150847107105 0 1 10 9 8 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e5 G with r0_7|b0_7
              · rcases e3 G with r0_5|b0_5
                · rcases e1 G with r0_3|b0_3
                  · rcases e53 G with r7_9|b7_9
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 297165821985 0 1 7 9 8 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 106173860873505 0 1 4 5 2 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_0 G r0_9))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 123435620501025 0 1 8 9 5 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 150978422645505 0 3 2 5 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 70950268707585 0 3 2 11 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 123421626243105 0 1 5 9 7 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                · exact Or.inr (fast10 11026878994465 0 1 5 4 6 7 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_0 G b0_10))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e11 G with r1_3|b1_3
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 580698638625 0 1 7 6 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e16 G with r1_8|b1_8
                            · exact Or.inl (fast9 123435620501025 0 1 8 9 5 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · rcases e9 G with r0_11|b0_11
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 363334743585 0 1 3 8 9 2 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 158675289441825 0 1 4 5 9 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 150976814134305 0 1 3 2 9 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) r5_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 11438907430945 0 1 4 6 7 9 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 186106671235105 0 1 8 9 7 6 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 11357631554320 1 3 2 8 9 7 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_1 G b1_10))
                      · exact Or.inr (fast10 167651452330240 2 3 4 5 6 7 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8))
                  · rcases e52 G with r7_8|b7_8
                    · rcases e14 G with r1_6|b1_6
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 653965853985 0 1 6 7 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 123491454223905 0 1 4 5 9 2 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 111670282159905 0 1 6 7 10 11 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) r2_5 r5_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 7113875368225 0 1 4 6 7 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 7112521722145 0 1 6 4 5 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 3334878898465 0 1 10 5 4 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                · rcases e30 G with r3_6|b3_6
                  · rcases e17 G with r1_9|b1_9
                    · rcases e52 G with r7_8|b7_8
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150994681857825 0 1 7 8 9 5 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e14 G with r1_6|b1_6
                          · exact Or.inl (fast9 517868635425 0 1 6 3 2 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 123370083489825 0 1 9 8 7 6 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                            · exact Or.inr (fast10 7112521722145 0 1 6 4 5 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 3326329046305 0 1 10 3 2 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 150856442275105 0 1 9 8 2 3 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                  · exact Or.inr (fast10 3595032950305 0 1 10 9 8 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 3597723530785 0 1 10 9 8 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))
          · rcases e16 G with r1_8|b1_8
            · rcases e31 G with r3_7|b3_7
              · rcases e3 G with r0_5|b0_5
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150922583868705 0 1 8 9 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 632777893665 0 1 8 6 7 3 2 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_9 (r9_0 G r0_9))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 290066560545 0 1 8 9 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 289651844385 0 1 8 9 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 141026988655905 0 1 8 9 2 7 6 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_0 G r0_5))
                          · exact Or.inr (fast10 108854242723105 0 1 10 3 2 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 109148015003425 0 1 10 9 8 11 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_2 G b2_11) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 184207731400960 2 3 7 6 4 5 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_2 G b2_11))
            · rcases e3 G with r0_5|b0_5
              · rcases e30 G with r3_6|b3_6
                · rcases e52 G with r7_8|b7_8
                  · rcases e1 G with r0_3|b0_3
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 345615078945 0 1 4 5 9 2 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_7 (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 361739880225 0 1 7 8 9 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_0 G r0_6))
                        · exact Or.inr (fast10 111338605610785 0 1 8 9 10 11 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 146522816096545 0 1 8 9 10 5 4 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 589290296865 0 1 7 6 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 73712779355425 0 1 10 11 2 3 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                · rcases e5 G with r0_7|b0_7
                  · rcases e53 G with r7_9|b7_9
                    · rcases e2 G with r0_4|b0_4
                      · rcases e52 G with r7_8|b7_8
                        · rcases e35 G with r3_11|b3_11
                          · exact Or.inl (fast9 87961811642145 0 1 7 6 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 94558881384225 0 1 7 6 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 158701058130945 0 4 5 2 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 181707188177185 0 1 8 9 10 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_0 G b0_11))
                        · exact Or.inr (fast10 184053366595840 2 3 6 7 8 9 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_2 G b2_11))
                      · exact Or.inr (fast10 111338588899105 0 1 8 9 10 11 2 3 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_0 G b0_4))
                    · exact Or.inr (fast10 169540697094160 1 8 9 7 6 4 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 5788163080225 0 1 8 9 10 5 4 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 146522820405025 0 1 8 9 10 3 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
    · rcases e53 G with r7_9|b7_9
      · rcases e33 G with r3_9|b3_9
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 74287448885025 0 1 10 11 6 7 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_9 (r9_0 G r0_9))
          · rcases e52 G with r7_8|b7_8
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150931173814785 0 2 3 9 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e11 G with r1_3|b1_3
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 111671414633505 0 1 3 2 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_0 G r0_9))
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 132561313477665 0 1 3 2 7 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 345900279585 0 1 4 5 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158701054866465 0 1 3 2 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 184206856774945 0 1 4 5 2 3 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_0 G b0_11))
                      · rcases e16 G with r1_8|b1_8
                        · rcases e43 G with r5_7|b5_7
                          · rcases e32 G with r3_8|b3_8
                            · rcases e2 G with r0_4|b0_4
                              · exact Or.inl (fast9 508157309985 0 1 3 2 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                              · rcases e19 G with r1_11|b1_11
                                · exact Or.inl (fast9 53430802478625 0 1 11 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 59734415276065 0 1 11 8 9 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 3595064403745 0 1 10 9 8 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 109150596431905 0 1 10 9 8 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 5785497724705 0 1 8 9 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
                · rcases e48 G with r6_8|b6_8
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 70876439546145 0 1 7 11 6 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 169327061251105 0 1 3 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 169359273505825 0 1 3 2 5 4 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_8 b8_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e11 G with r1_3|b1_3
              · rcases e6 G with r0_8|b0_8
                · rcases e59 G with r9_11|b9_11
                  · exact Or.inl (fast9 123735155684385 0 1 3 2 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (fast10 151141319123200 2 3 4 6 7 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5))
                · exact Or.inr (fast10 3344041461025 0 1 10 3 2 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_0 G b0_8))
              · exact Or.inr (fast10 169361134658320 1 3 2 5 4 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_1 G b1_10))
        · rcases e16 G with r1_8|b1_8
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 150922583868705 0 1 8 9 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e19 G with r1_11|b1_11
              · rcases e43 G with r5_7|b5_7
                · rcases e4 G with r0_6|b0_6
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 290069021985 0 1 8 9 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 290068653345 0 1 8 9 2 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                      · rcases e35 G with r3_11|b3_11
                        · exact Or.inl (fast9 141026744366625 0 1 8 9 7 2 3 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_0 G r0_6))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 148723594167585 0 1 8 9 2 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                          · exact Or.inr (fast10 94783362638080 2 3 9 8 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                  · exact Or.inr (fast10 169840224724225 0 6 4 5 2 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 111276573794560 2 3 9 8 10 11 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5))
              · exact Or.inr (fast10 64360090465825 0 1 11 4 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
          · rcases e5 G with r0_7|b0_7
            · rcases e8 G with r0_10|b0_10
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 150909702243585 0 4 5 9 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (fast10 167413538248225 0 1 8 9 3 2 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
              · exact Or.inr (fast10 169612561372705 0 1 8 9 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 290606044705 0 1 8 9 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 151076894613760 2 3 4 6 7 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5))

theorem b910_269 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (r2_9 : G.red 2 9) (r6_11 : G.red 6 11) (b4_11 : G.blue 4 11) (b5_10 : G.blue 5 10) (r0_9 : G.red 0 9) (_b4_10 : G.blue 4 10) (b3_10 : G.blue 3 10) (b2_7 : G.blue 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e16 G with r1_8|b1_8
  · rcases e35 G with r3_11|b3_11
    · exact Or.inl (fast9 71023273718385 0 2 3 11 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
    · rcases e59 G with r9_11|b9_11
      · rcases e3 G with r0_5|b0_5
        · rcases e26 G with r2_10|b2_10
          · exact Or.inl (fast9 95108637656865 0 1 7 6 11 10 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 150858159358545 0 2 9 8 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e44 G with r5_8|b5_8
              · rcases e14 G with r1_6|b1_6
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 580951279905 0 1 6 7 4 5 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e31 G with r3_7|b3_7
                    · exact Or.inl (fast9 516529608225 0 1 6 7 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                    · rcases e29 G with r3_5|b3_5
                      · exact Or.inl (fast9 70738169071905 0 1 6 11 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                      · rcases e17 G with r1_9|b1_9
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 516277949985 0 1 7 6 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                          · rcases e12 G with r1_4|b1_4
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 225642414705 0 2 9 8 5 4 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_1 G r1_4) r1_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e18 G with r1_10|b1_10
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 74184379072545 0 1 10 11 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 94781348250225 0 2 9 8 11 10 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_1 G r1_10) r1_4 (r4_5 G) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 169841884668160 2 3 5 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10))
                                · exact Or.inr (fast10 108854239393825 0 1 10 5 4 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_11 (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 88477208151585 0 1 7 6 11 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                              · exact Or.inr (fast10 169326774802465 0 1 4 5 3 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_6 (b6_7 G) (b7_2 G b2_7) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 572112529185 0 1 7 6 8 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
                            · exact Or.inr (fast10 11220343608865 0 1 9 8 3 2 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 11218546231585 0 1 9 8 6 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 134141552649505 0 1 6 7 2 3 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_4 G b4_11) (b4_5 G) b5_10 (b10_0 G b0_10))
              · rcases e49 G with r6_9|b6_9
                · rcases e11 G with r1_3|b1_3
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 123581644157505 0 2 3 1 8 9 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                    · rcases e17 G with r1_9|b1_9
                      · rcases e33 G with r3_9|b3_9
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 345587069985 0 1 3 2 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                          · rcases e58 G with r9_10|b9_10
                            · exact Or.inl (fast9 95039908776225 0 1 7 6 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_9 G r9_10) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 57546815054080 2 3 11 10 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                        · exact Or.inr (fast10 169694702617345 0 7 2 3 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 11220725139745 0 1 9 8 5 4 6 7 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 11035222684705 0 1 3 2 7 6 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 76448964747520 2 3 4 11 10 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
        · rcases e18 G with r1_10|b1_10
          · rcases e11 G with r1_3|b1_3
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 123735155683905 0 2 3 1 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (fast10 150677454288385 0 5 4 6 7 2 3 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
            · exact Or.inr (fast10 150634546803745 0 1 3 2 7 6 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
          · exact Or.inr (fast10 73669303424545 0 1 10 11 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 59672823865600 2 3 11 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
  · rcases e57 G with r8_11|b8_11
    · rcases e1 G with r0_3|b0_3
      · exact Or.inl (fast9 88468608817185 0 1 7 6 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
      · exact Or.inr (fast10 4413202016545 0 1 8 10 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
    · rcases e4 G with r0_6|b0_6
      · rcases e1 G with r0_3|b0_3
        · rcases e13 G with r1_5|b1_5
          · rcases e2 G with r0_4|b0_4
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 276581393265 0 3 2 9 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 111633334739200 2 3 4 5 10 11 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (fast10 75881486378785 0 1 8 11 10 3 2 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
          · exact Or.inr (fast10 167170128705040 1 5 4 6 7 2 3 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_1 G b1_8))
        · exact Or.inr (fast10 4413202016545 0 1 8 10 5 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 4413520771105 0 1 8 10 5 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
end WildCycles.Offset
