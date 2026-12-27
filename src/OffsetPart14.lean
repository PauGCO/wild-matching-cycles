import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_290 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (b2_9 : G.blue 2 9) (r5_11 : G.red 5 11) (r7_11 : G.red 7 11) (b3_8 : G.blue 3 8) (r1_5 : G.red 1 5) (b0_7 : G.blue 0 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · rcases e9 G with r0_11|b0_11
    · rcases e24 G with r2_8|b2_8
      · rcases e49 G with r6_9|b6_9
        · exact Or.inl (fast9 70885586241825 0 1 5 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
        · rcases e22 G with r2_6|b2_6
          · exact Or.inl (fast9 158628295214625 0 1 5 9 8 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
          · rcases e41 G with r4_11|b4_11
            · exact Or.inl (fast9 70884952181025 0 1 7 11 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 167413535867505 0 2 8 9 5 4 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_10 (r10_11 G) (r11_0 G r0_11))
              · exact Or.inr (fast10 75894907697185 0 1 4 11 10 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
      · rcases e29 G with r3_5|b3_5
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 434671487265 0 1 7 6 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 111051554195745 0 1 7 6 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
            · rcases e12 G with r1_4|b1_4
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 70803348556065 0 1 7 11 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                · rcases e17 G with r1_9|b1_9
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 158331943736865 0 1 4 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 87962662701345 0 1 4 5 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 75867115391265 0 1 7 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 167495138816625 0 2 3 5 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_1 G r1_8) r1_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 9086691665185 0 1 8 9 2 3 4 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 132176158938145 0 1 9 2 3 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 9241310217505 0 1 4 3 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
        · rcases e16 G with r1_8|b1_8
          · rcases e8 G with r0_10|b0_10
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 150929453101665 0 2 3 9 8 1 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_5 r5_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e51 G with r6_11|b6_11
                · rcases e20 G with r2_4|b2_4
                  · exact Or.inl (fast9 150634825450065 0 2 4 5 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_1 G r1_5) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 158619456110625 0 1 8 9 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 150931428605985 0 1 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 151066892055105 0 2 3 1 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 518235960865 0 1 3 5 4 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 57198915384865 0 1 11 10 8 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 150931328073825 0 4 5 9 8 1 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8) r1_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                  · exact Or.inr (fast10 148806272431105 0 4 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 11584119531265 0 7 6 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 290606048545 0 1 8 9 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 186333448656385 0 7 6 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 3662148040225 0 1 10 8 9 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_291 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (b2_9 : G.blue 2 9) (r5_11 : G.red 5 11) (r7_11 : G.red 7 11) (b3_8 : G.blue 3 8) (b1_5 : G.blue 1 5) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · rcases e48 G with r6_8|b6_8
    · exact Or.inl (fast9 151067764457505 0 1 7 6 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
    · rcases e31 G with r3_7|b3_7
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 151067965796865 0 2 3 7 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e7 G with r0_9|b0_9
          · rcases e4 G with r0_6|b0_6
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 150633906062625 0 1 7 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e19 G with r1_11|b1_11
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 150785027495025 0 9 8 2 3 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_1 G r1_7) r1_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 95177356541985 0 1 7 6 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 105842763401505 0 1 8 9 5 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · rcases e27 G with r2_11|b2_11
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 88580286346785 0 1 7 6 11 2 3 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_5 r5_9 (r9_0 G r0_9))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 130362013397505 0 2 3 7 6 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e41 G with r4_11|b4_11
                                  · exact Or.inl (fast9 106172405728545 0 1 7 3 2 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                                  · exact Or.inr (fast10 95286117802240 2 3 5 4 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                                · exact Or.inr (fast10 185845251327265 0 1 5 3 2 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 130362013397505 0 2 3 7 6 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                            · exact Or.inr (fast10 113295199782160 1 5 4 3 2 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_1 G b1_8))
                    · rcases e18 G with r1_10|b1_10
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 108853535738145 0 1 10 4 5 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 111639092277825 0 2 3 1 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 130361661080865 0 1 7 3 2 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 129787875296545 0 1 5 4 2 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 131960029127440 1 3 2 8 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_1 G b1_5))
                      · exact Or.inr (fast10 169352576062480 1 5 4 2 3 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 130362013397505 0 2 3 7 6 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 185845250479120 1 5 4 2 3 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_1 G b1_11))
            · exact Or.inr (fast10 517983196705 0 1 5 4 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 718957480225 0 1 5 4 6 7 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_0 G b0_9))
      · rcases e9 G with r0_11|b0_11
        · rcases e6 G with r0_8|b0_8
          · rcases e18 G with r1_10|b1_10
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 111639931125825 0 6 7 1 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e41 G with r4_11|b4_11
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 111639964680225 0 1 7 6 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
                  · exact Or.inr (fast10 10411171927585 0 1 5 4 3 2 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_0 G b0_6))
                · exact Or.inr (fast10 94590651891745 0 1 5 4 11 10 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 11584938403600 1 5 4 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_1 G b1_10))
          · exact Or.inr (fast10 663122901025 0 1 5 4 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 186332864599585 0 1 5 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e30 G with r3_6|b3_6
    · rcases e57 G with r8_11|b8_11
      · rcases e27 G with r2_11|b2_11
        · rcases e23 G with r2_7|b2_7
          · rcases e12 G with r1_4|b1_4
            · exact Or.inl (fast9 123516821375265 0 1 4 5 9 8 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
            · rcases e51 G with r6_11|b6_11
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 123146217280545 0 1 7 2 3 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 105850391791905 0 1 7 9 8 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 148473630446625 0 1 7 2 3 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                      · exact Or.inr (fast10 525683955745 0 1 5 4 6 7 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 11478454523425 0 1 5 4 3 2 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_7 G b7_9) (b7_6 G) b6_10 (b10_0 G b0_10))
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 70803458656545 0 1 7 11 8 9 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 169805964662305 0 1 5 4 3 2 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_6 G b6_9) b6_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 11035468924705 0 1 5 4 6 7 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 169831600248865 0 1 5 4 3 8 9 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 169840190182945 0 1 5 4 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 11583614117665 0 1 5 4 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))

theorem b910_292 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (b2_9 : G.blue 2 9) (r5_11 : G.red 5 11) (b7_11 : G.blue 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · rcases e42 G with r5_6|b5_6
    · rcases e6 G with r0_8|b0_8
      · rcases e50 G with r6_10|b6_10
        · exact Or.inl (fast9 111051554195745 0 1 7 6 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 589860713025 0 2 3 1 7 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e9 G with r0_11|b0_11
            · rcases e12 G with r1_4|b1_4
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 167127651005025 0 2 3 5 4 1 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e4 G with r0_6|b0_6
                  · rcases e58 G with r9_10|b9_10
                    · exact Or.inl (fast9 113838985838625 0 1 7 6 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 167127466127985 0 2 3 5 6 7 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 290066924145 0 2 8 9 5 4 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 158845915955265 0 6 7 1 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e13 G with r1_5|b1_5
                              · rcases e2 G with r0_4|b0_4
                                · rcases e8 G with r0_10|b0_10
                                  · rcases e7 G with r0_9|b0_9
                                    · rcases e48 G with r6_8|b6_8
                                      · exact Or.inl (fast9 434671487265 0 1 7 6 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e44 G with r5_8|b5_8
                                        · rcases e51 G with r6_11|b6_11
                                          · exact Or.inl (fast9 150634825265745 0 2 3 5 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_1 G r1_5) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e46 G with r5_10|b5_10
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 370246977825 0 1 7 6 9 8 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e59 G with r9_11|b9_11
                                                · exact Or.inl (fast9 151140776804385 0 1 7 6 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                                · rcases e5 G with r0_7|b0_7
                                                  · rcases e22 G with r2_6|b2_6
                                                    · exact Or.inl (fast9 653714810145 0 1 7 6 2 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                                                    · rcases e30 G with r3_6|b3_6
                                                      · exact Or.inl (fast9 40072852065 0 2 3 6 7 1 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) r5_8 (r8_0 G r0_8))
                                                      · rcases e43 G with r5_7|b5_7
                                                        · rcases e32 G with r3_8|b3_8
                                                          · exact Or.inl (fast9 443259324705 0 1 7 6 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                                          · rcases e33 G with r3_9|b3_9
                                                            · exact Or.inl (fast9 507683834145 0 1 7 6 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                                            · rcases e21 G with r2_5|b2_5
                                                              · rcases e1 G with r0_3|b0_3
                                                                · rcases e34 G with r3_10|b3_10
                                                                  · exact Or.inl (fast9 167126645110305 0 1 7 6 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                                  · rcases e35 G with r3_11|b3_11
                                                                    · exact Or.inl (fast9 150633970693665 0 1 7 6 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                                                    · rcases e26 G with r2_10|b2_10
                                                                      · exact Or.inl (fast9 167126645106465 0 1 7 6 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                                                      · rcases e27 G with r2_11|b2_11
                                                                        · exact Or.inl (fast9 150633970689825 0 1 7 6 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                                                        · rcases e16 G with r1_8|b1_8
                                                                          · exact Or.inl (fast9 654533735025 0 2 3 5 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_1 G r1_7) r1_8 (r8_9 G) (r9_0 G r0_9))
                                                                          · exact Or.inr (fast10 169541804381200 1 8 9 2 3 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                                                                · exact Or.inr (fast10 109432881064225 0 1 10 6 7 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                                              · exact Or.inr (fast10 169904716456720 1 3 2 5 4 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                                                        · exact Or.inr (fast10 169906058502160 1 3 4 5 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                                                  · exact Or.inr (fast10 167562360927265 0 1 3 2 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 146962880078080 2 3 4 5 10 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
                                        · exact Or.inr (fast10 169344241115920 1 3 2 8 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                                    · exact Or.inr (fast10 149161613996065 0 1 3 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 134512084268065 0 1 3 2 9 8 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 8132672238625 0 1 3 2 8 9 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                              · exact Or.inr (fast10 6959871370000 1 3 2 8 9 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                            · exact Or.inr (fast10 8130518397985 0 1 3 2 8 9 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 148806020641825 0 1 3 2 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 130041023963920 1 3 2 9 8 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_1 G b1_4))
            · exact Or.inr (fast10 183990359176225 0 1 3 2 9 8 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_0 G b0_11))
      · rcases e8 G with r0_10|b0_10
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 150634791711345 0 2 3 5 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_6 (r6_7 G) (r7_1 G r1_7) r1_11 (r11_10 G) (r10_0 G r0_10))
          · exact Or.inr (fast10 53439141148705 0 1 11 7 6 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 169541804381185 0 8 9 2 3 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 132668943704320 2 3 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
  · exact Or.inr (fast10 132668942721280 2 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))

theorem b910_293 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (r1_7 : G.red 1 7) (b3_4 : G.blue 3 4) (b2_9 : G.blue 2 9) (b5_11 : G.blue 5 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e31 G with r3_7|b3_7
  · rcases e16 G with r1_8|b1_8
    · rcases e43 G with r5_7|b5_7
      · rcases e4 G with r0_6|b0_6
        · rcases e20 G with r2_4|b2_4
          · exact Or.inl (fast9 371670057585 0 2 4 5 9 8 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8) r1_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 436097528385 0 2 3 1 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e9 G with r0_11|b0_11
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 507888874065 0 2 3 7 1 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                · exact Or.inr (fast10 148803447043105 0 1 3 2 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
              · rcases e48 G with r6_8|b6_8
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 362712959265 0 1 6 8 9 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 186332911785505 0 1 6 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 176291355046945 0 1 3 2 9 8 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
        · rcases e19 G with r1_11|b1_11
          · rcases e54 G with r7_10|b7_10
            · rcases e10 G with r1_2|b1_2
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 507888874065 0 2 3 7 1 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 289496140065 0 1 8 9 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 76373279545345 0 4 5 11 10 8 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 130038901572385 0 1 2 9 8 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
            · rcases e12 G with r1_4|b1_4
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 589492007505 0 2 3 7 1 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e35 G with r3_11|b3_11
                  · rcases e18 G with r1_10|b1_10
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 150929449055760 1 4 5 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10))
                      · exact Or.inr (fast10 92402772052225 0 6 7 10 11 5 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 3961117898785 0 1 10 7 6 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 62300484870400 2 3 11 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
              · exact Or.inr (fast10 9241058559265 0 1 4 3 2 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 57608564737825 0 1 11 10 8 9 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_0 G b0_6))
      · exact Or.inr (fast10 132668660588800 2 3 4 6 7 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
    · rcases e8 G with r0_10|b0_10
      · rcases e43 G with r5_7|b5_7
        · rcases e14 G with r1_6|b1_6
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 151076603953185 0 1 6 7 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e7 G with r0_9|b0_9
              · rcases e41 G with r4_11|b4_11
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 443510982945 0 1 6 7 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 150977821212705 0 1 6 7 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 93061613297920 2 3 8 10 11 5 4 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_2 G b2_9))
                · rcases e55 G with r7_11|b7_11
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 95177608200225 0 1 6 7 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 443510982945 0 1 6 7 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 619608233505 0 1 6 7 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 619893437025 0 2 3 6 7 1 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                            · rcases e50 G with r6_10|b6_10
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 150785396593665 0 9 8 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e29 G with r3_5|b3_5
                                  · exact Or.inl (fast9 92360645052705 0 1 6 10 11 7 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e52 G with r7_8|b7_8
                                    · exact Or.inl (fast9 111705455604225 0 2 3 6 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 76594420261120 2 3 5 11 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                              · rcases e5 G with r0_7|b0_7
                                · rcases e52 G with r7_8|b7_8
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e23 G with r2_7|b2_7
                                      · exact Or.inl (fast9 581490984225 0 1 6 3 2 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 75911235016720 1 4 5 11 10 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_1 G b1_8))
                                    · exact Or.inr (fast10 167568159753505 0 1 4 3 2 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 95286118785280 2 3 4 5 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                                · exact Or.inr (fast10 131970000704545 0 1 4 2 3 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e37 G with r4_7|b4_7
                              · rcases e18 G with r1_10|b1_10
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167264652623985 0 9 5 4 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 176209750680865 0 1 8 9 2 3 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_0 G b0_11))
                                · exact Or.inr (fast10 169539648574480 1 8 9 2 3 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                              · exact Or.inr (fast10 132668375507200 2 3 6 7 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                            · exact Or.inr (fast10 92374697412385 0 1 8 10 11 4 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e18 G with r1_10|b1_10
                      · rcases e59 G with r9_11|b9_11
                        · exact Or.inl (fast9 151115259727905 0 1 6 7 3 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 r5_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e22 G with r2_6|b2_6
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 9897273480225 0 1 6 2 3 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
                            · rcases e35 G with r3_11|b3_11
                              · exact Or.inl (fast9 73669298641185 0 1 10 11 3 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 9897587656065 0 4 5 3 2 6 7 1 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_0 G r0_10))
                                · exact Or.inr (fast10 123435364279585 0 1 8 9 2 3 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 7697748013665 0 2 3 7 6 1 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_1 G r1_6) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 146744440725760 2 3 4 5 10 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6))
                            · exact Or.inr (fast10 141027240969505 0 1 8 9 2 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) b7_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 169541804381200 1 8 9 2 3 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 132668942721280 2 3 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
              · exact Or.inr (fast10 93059063187745 0 1 8 10 11 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_0 G b0_9))
          · rcases e50 G with r6_10|b6_10
            · rcases e7 G with r0_9|b0_9
              · rcases e9 G with r0_11|b0_11
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 167415263527425 0 2 8 9 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 111669963866145 0 1 7 3 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 130396012434465 0 1 7 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 167127114020385 0 1 4 5 7 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 9896548726305 0 1 7 5 4 2 3 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_6 r6_10 (r10_0 G r0_10))
                                · rcases e55 G with r7_11|b7_11
                                  · rcases e48 G with r6_8|b6_8
                                    · exact Or.inl (fast9 7250827564065 0 1 7 2 3 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_10 (r10_6 G r6_10) r6_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 167495944138785 0 1 7 5 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e18 G with r1_10|b1_10
                                        · rcases e21 G with r2_5|b2_5
                                          · exact Or.inl (fast9 167126694389025 0 1 7 5 2 3 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) r3_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e58 G with r9_10|b9_10
                                            · exact Or.inl (fast9 3575146121505 0 1 10 9 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e37 G with r4_7|b4_7
                                              · exact Or.inl (fast9 3918629651745 0 1 10 3 2 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                                              · exact Or.inr (fast10 167633741881600 2 3 4 7 6 8 9 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5))
                                        · exact Or.inr (fast10 169612595914000 1 6 8 9 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10))
                                  · exact Or.inr (fast10 148806020772880 1 4 3 2 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
                              · exact Or.inr (fast10 76373279545360 1 4 5 11 10 8 9 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_1 G b1_6))
                        · exact Or.inr (fast10 150676889293840 1 6 7 2 3 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                    · exact Or.inr (fast10 95219462928400 1 6 4 5 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
                · exact Or.inr (fast10 186332911785505 0 1 6 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 93059063187745 0 1 8 10 11 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_0 G b0_9))
            · exact Or.inr (fast10 74328743245840 1 6 10 11 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
        · exact Or.inr (fast10 132668660588800 2 3 4 6 7 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
      · exact Or.inr (fast10 169612562359585 0 1 8 9 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
  · exact Or.inr (fast10 132668123848960 2 3 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))

theorem b910_294 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (r1_8 : G.red 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · exact Or.inl (fast9 113537465747745 0 1 8 9 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
  · rcases e21 G with r2_5|b2_5
    · rcases e39 G with r4_9|b4_9
      · exact Or.inl (fast9 123433071773985 0 1 8 9 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
      · rcases e9 G with r0_11|b0_11
        · rcases e22 G with r2_6|b2_6
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 158618880083745 0 1 8 9 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 289781713185 0 1 8 9 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
              · rcases e3 G with r0_5|b0_5
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 140751540352545 0 1 8 7 6 2 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_0 G r0_5))
                  · rcases e54 G with r7_10|b7_10
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 129756666300705 0 1 8 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 141025344517665 0 1 8 9 6 2 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_0 G r0_5))
                        · rcases e10 G with r1_2|b1_2
                          · exact Or.inl (fast9 111640216338960 1 2 6 7 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_1 G r1_8))
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 6886851086625 0 1 8 9 5 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                            · exact Or.inr (fast10 4916283585040 1 2 3 10 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e58 G with r9_10|b9_10
                        · exact Or.inl (fast9 111338446682145 0 1 8 9 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 148721838231585 0 1 8 9 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 167413652915745 0 1 8 9 5 2 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) r2_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e55 G with r7_11|b7_11
                                · exact Or.inl (fast9 158619707377185 0 1 8 9 5 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 158617442879265 0 1 8 9 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                                  · rcases e42 G with r5_6|b5_6
                                    · exact Or.inl (fast9 158617543149345 0 1 8 9 5 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                                    · rcases e8 G with r0_10|b0_10
                                      · exact Or.inl (fast9 150920861087265 0 1 8 9 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e11 G with r1_3|b1_3
                                        · rcases e6 G with r0_8|b0_8
                                          · rcases e59 G with r9_11|b9_11
                                            · rcases e32 G with r3_8|b3_8
                                              · rcases e43 G with r5_7|b5_7
                                                · exact Or.inl (fast9 516811690785 0 1 2 6 7 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                                · rcases e12 G with r1_4|b1_4
                                                  · exact Or.inl (fast9 158909499401505 0 1 4 5 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                  · rcases e51 G with r6_11|b6_11
                                                    · exact Or.inl (fast9 106141618025505 0 1 3 2 6 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
                                                    · exact Or.inr (fast10 169686515187745 0 1 7 8 9 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                                              · exact Or.inr (fast10 11648824079905 0 1 7 6 4 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                            · exact Or.inr (fast10 109214451769600 2 3 10 8 9 11 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
                                          · exact Or.inr (fast10 9458390758945 0 1 7 6 4 2 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 11036042540065 0 1 3 2 4 5 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_8 b8_10 (b10_0 G b0_10))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 158617442879265 0 1 8 9 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 123433070790945 0 1 8 9 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 130103955204385 0 1 7 8 9 10 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 9239347439905 0 1 7 6 4 9 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 105841035343905 0 1 8 9 5 11 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_0 G r0_6))
                        · exact Or.inr (fast10 6006948512545 0 1 2 3 10 8 9 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) (b6_0 G b0_6))
                · rcases e51 G with r6_11|b6_11
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 158619455718945 0 1 8 9 5 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 7177706755105 0 1 7 2 3 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 95138704064545 0 1 7 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
          · rcases e2 G with r0_4|b0_4
            · rcases e13 G with r1_5|b1_5
              · rcases e58 G with r9_10|b9_10
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 167632576730145 0 1 5 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 111338446682145 0 1 8 9 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
                    · exact Or.inr (fast10 580704101665 0 1 7 6 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 70875559309905 0 2 3 11 1 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_1 G r1_11) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e1 G with r0_3|b0_3
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 148446960325665 0 1 8 2 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                        · rcases e5 G with r0_7|b0_7
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 113252250965025 0 1 5 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 298906056225 0 1 5 9 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 70401362253345 0 1 5 11 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                                · rcases e20 G with r2_4|b2_4
                                  · exact Or.inl (fast9 158617442879265 0 1 8 9 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 186333448783120 1 7 6 3 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                          · rcases e33 G with r3_9|b3_9
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 92874375981345 0 1 5 10 11 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                              · rcases e28 G with r3_4|b3_4
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 158909498414625 0 1 5 4 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 59672816023585 0 1 11 9 8 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 57177445660705 0 1 11 10 5 4 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 57589757212705 0 1 11 10 4 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 57608531061025 0 1 11 10 8 9 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 186187419780880 1 7 6 4 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_1 G b1_11))
              · exact Or.inr (fast10 6896260184080 1 5 4 9 8 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
            · exact Or.inr (fast10 8350289519905 0 1 7 6 2 3 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
        · rcases e42 G with r5_6|b5_6
          · rcases e25 G with r2_9|b2_9
            · rcases e32 G with r3_8|b3_8
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 151058302125345 0 1 8 3 2 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 427759256865 0 1 8 3 2 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_9 (r9_5 G r5_9) r5_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74174093613345 0 1 10 11 3 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_0 G r0_2))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 94572898175265 0 1 8 3 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                        · rcases e13 G with r1_5|b1_5
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 113537599932705 0 1 8 9 5 11 10 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6) (r2_0 G r0_2))
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 105842897586465 0 1 8 9 5 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e20 G with r2_4|b2_4
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 76308687128865 0 1 5 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e31 G with r3_7|b3_7
                                    · exact Or.inl (fast9 581233043745 0 1 5 6 7 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · rcases e11 G with r1_3|b1_3
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 70370763094305 0 1 3 11 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 362513709345 0 1 3 8 9 7 6 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_0 G r0_2))
                                          · rcases e40 G with r4_10|b4_10
                                            · exact Or.inl (fast9 75866444282145 0 1 3 11 10 4 5 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_0 G r0_2))
                                            · rcases e24 G with r2_8|b2_8
                                              · rcases e10 G with r1_2|b1_2
                                                · rcases e26 G with r2_10|b2_10
                                                  · exact Or.inl (fast9 132302178892065 0 1 3 8 9 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                                  · rcases e6 G with r0_8|b0_8
                                                    · exact Or.inl (fast9 70957160347425 0 1 3 11 5 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_0 G r0_8))
                                                    · exact Or.inr (fast10 3961688445985 0 1 10 2 3 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                                                · exact Or.inr (fast10 186334203757345 0 1 2 3 7 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 186325077083425 0 1 7 3 2 8 9 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186334019203105 0 1 3 7 6 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · rcases e1 G with r0_3|b0_3
                                  · rcases e48 G with r6_8|b6_8
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 31511054625 0 1 5 4 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e31 G with r3_7|b3_7
                                        · exact Or.inl (fast9 371635295265 0 1 5 2 9 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 186333666886945 0 1 7 3 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 11429780887585 0 1 7 6 8 9 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_0 G b0_10))
                                  · exact Or.inr (fast10 6005237262625 0 1 7 6 10 8 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 123433171061025 0 1 8 9 5 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_6 r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 183990110912545 0 1 5 4 9 8 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_0 G b0_11))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e13 G with r1_5|b1_5
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 88248701905185 0 1 8 9 11 3 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_3 G r3_11) r3_4 (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                            · exact Or.inr (fast10 184272149308705 0 1 7 6 2 3 10 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_0 G b0_11))
                          · exact Or.inr (fast10 6896260184080 1 5 4 9 8 10 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
                        · exact Or.inr (fast10 11584399697185 0 1 7 6 2 3 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 b4_9 (b9_8 G) b8_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 186260719501345 0 1 7 6 4 9 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186230654732065 0 1 7 6 4 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186333739221025 0 1 7 6 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e17 G with r1_9|b1_9
      · rcases e6 G with r0_8|b0_8
        · rcases e9 G with r0_11|b0_11
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 129948535064865 0 1 9 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e37 G with r4_7|b4_7
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 207891040545 0 1 9 5 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 158554716045345 0 1 9 8 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 167333658427425 0 1 9 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 289781713185 0 1 8 9 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 141027135885345 0 1 8 9 5 4 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
                            · rcases e33 G with r3_9|b3_9
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 123433071773985 0 1 8 9 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 95138955731200 2 3 6 7 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
                              · exact Or.inr (fast10 132166439215360 2 3 9 8 6 7 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5))
                        · exact Or.inr (fast10 6619425909025 0 1 7 6 8 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 6619427141665 0 1 7 6 8 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
              · rcases e49 G with r6_9|b6_9
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 129949939829025 0 1 9 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 123352876353825 0 1 9 6 7 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 158617442879265 0 1 8 9 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                      · rcases e7 G with r0_9|b0_9
                        · rcases e19 G with r1_11|b1_11
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 158772061549185 0 2 3 4 5 9 8 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_0 G r0_11))
                            · rcases e23 G with r2_7|b2_7
                              · exact Or.inl (fast9 158619131741985 0 1 8 9 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                              · rcases e51 G with r6_11|b6_11
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 88169072593185 0 1 9 5 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 123489004783905 0 1 4 5 9 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_6 G r6_9) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 123434507995425 0 1 8 9 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 70875559309905 0 2 3 11 1 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_1 G r1_11) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 6894237939745 0 1 7 9 8 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 123433071773985 0 1 8 9 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 130041285648640 2 3 4 9 8 10 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_2 G b2_5))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 123433074124065 0 1 8 9 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 186333453878800 1 7 6 4 5 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                            · exact Or.inr (fast10 57176911140385 0 1 11 10 3 2 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_5 b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                        · exact Or.inr (fast10 9522753336865 0 1 7 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · rcases e11 G with r1_3|b1_3
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 70957160346225 0 2 3 11 5 4 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_1 G r1_4) r1_9 (r9_8 G) (r8_0 G r0_8))
                    · exact Or.inr (fast10 7179728999440 1 4 5 2 3 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                  · exact Or.inr (fast10 7179730232080 1 3 2 5 4 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
          · exact Or.inr (fast10 185818344163105 0 1 7 6 4 5 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 9939433391905 0 1 7 6 4 5 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_0 G b0_8))
      · exact Or.inr (fast10 9522535233040 1 7 6 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))

theorem b910_295 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (r2_9 : G.red 2 9) (r1_4 : G.red 1 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · exact Or.inl (fast9 88549345158945 0 1 4 5 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
  · rcases e58 G with r9_10|b9_10
    · exact Or.inl (fast9 130085973887265 0 1 4 5 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
    · rcases e26 G with r2_10|b2_10
      · rcases e32 G with r3_8|b3_8
        · exact Or.inl (fast9 88540755224865 0 1 4 5 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
        · rcases e55 G with r7_11|b7_11
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 123422481999120 1 4 5 9 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
            · rcases e9 G with r0_11|b0_11
              · rcases e21 G with r2_5|b2_5
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 158701310902305 0 1 4 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 158690458175265 0 1 4 8 9 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 158774207907105 0 1 4 5 2 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_0 G r0_11))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 158744260576545 0 1 4 5 2 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 123147605206305 0 1 4 5 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e30 G with r3_6|b3_6
                                · exact Or.inl (fast9 158331943740705 0 1 4 5 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 164929013482785 0 1 4 5 2 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 158845074888225 0 1 4 5 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                      · rcases e53 G with r7_9|b7_9
                                        · exact Or.inl (fast9 158812862633505 0 1 4 5 3 2 9 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_7 G r7_9) r7_11 (r11_0 G r0_11))
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 158331943736865 0 1 4 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                          · rcases e34 G with r3_10|b3_10
                                            · exact Or.inl (fast9 113251044264225 0 1 4 5 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 113547023517985 0 1 7 9 8 11 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 (b6_0 G b0_6))
                                  · exact Or.inr (fast10 132603692733985 0 1 7 6 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 148777671562785 0 1 4 5 9 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 158331943736865 0 1 4 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 507750230305 0 1 7 5 4 8 9 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 148867912083745 0 1 6 4 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150976694810145 0 1 4 5 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 11648830369825 0 1 7 6 4 5 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 167469369226785 0 1 4 5 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 9457573852705 0 1 6 4 5 2 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
              · rcases e28 G with r3_4|b3_4
                · rcases e22 G with r2_6|b2_6
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 105555133946145 0 1 4 5 3 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · exact Or.inr (fast10 186397341540385 0 1 6 4 5 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186398158120225 0 1 7 6 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186398158446625 0 1 7 6 4 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 148777671562785 0 1 4 5 9 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
            · rcases e21 G with r2_5|b2_5
              · rcases e22 G with r2_6|b2_6
                · rcases e28 G with r3_4|b3_4
                  · rcases e3 G with r0_5|b0_5
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 94560013469985 0 1 4 3 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 141179879638305 0 1 4 3 2 9 8 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_0 G r0_5))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 94560550340385 0 1 4 3 11 10 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) (r7_0 G r0_7))
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 141098275272225 0 1 4 8 9 2 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_0 G r0_5))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 111050734728225 0 1 6 2 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) r2_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 70371018757665 0 1 4 11 3 2 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 113838980964385 0 1 7 6 4 11 10 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 132604486746145 0 1 6 4 5 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 8285870989345 0 1 7 6 4 5 10 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                    · exact Or.inr (fast10 111340461555745 0 1 8 9 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 111340451110945 0 1 8 9 10 11 7 6 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_0 G b0_3))
                · exact Or.inr (fast10 111340450523425 0 1 8 9 10 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 150678026920705 0 3 2 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
      · rcases e29 G with r3_5|b3_5
        · rcases e28 G with r3_4|b3_4
          · rcases e57 G with r8_11|b8_11
            · exact Or.inl (fast9 106132941265185 0 1 4 5 3 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e31 G with r3_7|b3_7
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 581263640865 0 1 4 3 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e3 G with r0_5|b0_5
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 148435522240545 0 1 4 3 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 581435611425 0 1 4 5 3 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 551488280865 0 1 4 5 3 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e46 G with r5_10|b5_10
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 111600434641185 0 1 4 5 10 11 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
                            · exact Or.inr (fast10 167513186920225 0 1 7 6 9 3 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 88540755224865 0 1 4 5 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · exact Or.inr (fast10 7740410140705 0 1 7 6 4 5 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_0 G b0_8))
                  · rcases e55 G with r7_11|b7_11
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 87962662701345 0 1 4 5 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 5785466271265 0 1 8 9 10 2 3 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 76309634547745 0 1 7 11 10 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · rcases e3 G with r0_5|b0_5
                · rcases e44 G with r5_8|b5_8
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 74182684595745 0 1 10 11 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 123441661577505 0 1 4 9 8 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 3961688445985 0 1 10 2 3 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 151045417420065 0 1 4 3 2 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                    · exact Or.inr (fast10 11009985448225 0 1 8 5 4 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 4412955780385 0 1 8 10 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 9458390755105 0 1 7 6 4 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
        · exact Or.inr (fast10 9939433388065 0 1 7 6 4 5 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_0 G b0_8))

theorem b910_296 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (r2_9 : G.red 2 9) (b1_4 : G.blue 1 4) (r3_5 : G.red 3 5) (r1_10 : G.red 1 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e6 G with r0_8|b0_8
  · exact Or.inl (fast9 74255694849825 0 1 10 11 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
  · rcases e38 G with r4_8|b4_8
    · exact Or.inl (fast9 74247105284385 0 1 10 11 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
    · rcases e33 G with r3_9|b3_9
      · rcases e14 G with r1_6|b1_6
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 434923145505 0 1 6 7 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 550886537505 0 1 6 7 4 5 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 123490030094625 0 1 6 7 9 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 123506136221985 0 1 6 8 9 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e59 G with r9_11|b9_11
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 123558748522785 0 1 6 7 5 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 111601554323745 0 1 6 7 10 11 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 74079603808545 0 1 10 11 3 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 70811181418785 0 1 6 11 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 75866360416545 0 1 6 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e3 G with r0_5|b0_5
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 158880561653025 0 1 6 7 2 3 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_9 r9_11 (r11_0 G r0_11))
                                        · rcases e41 G with r4_11|b4_11
                                          · exact Or.inl (fast9 70849837504545 0 1 6 11 4 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                          · rcases e50 G with r6_10|b6_10
                                            · exact Or.inl (fast9 92908792346145 0 1 6 10 11 2 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 75911231936545 0 1 4 11 10 6 7 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_0 G b0_8))
                                      · rcases e55 G with r7_11|b7_11
                                        · exact Or.inl (fast9 88443096963105 0 1 6 7 11 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 75892888533025 0 1 7 11 10 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 129786668357665 0 1 4 5 7 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 185845500040225 0 1 4 2 3 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 74247104915745 0 1 10 11 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                              · rcases e42 G with r5_6|b5_6
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 151114183890465 0 1 6 5 3 2 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169352573965345 0 1 4 2 3 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 113913358385185 0 1 4 5 6 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 74217041525025 0 1 10 11 4 5 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 151114974516240 1 6 7 2 3 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_9 r9_11 (r11_10 G) (r10_1 G r1_10))
                          · exact Or.inr (fast10 75894337284385 0 1 4 11 10 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e46 G with r5_10|b5_10
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 5979724876065 0 1 6 7 10 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_5 G r5_10) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 74217042630945 0 1 10 11 3 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 73669550299425 0 1 10 11 3 5 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                            · exact Or.inr (fast10 149097105540385 0 1 4 3 2 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 111576963285025 0 1 4 5 10 11 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) b6_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 151158777905185 0 1 4 5 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 74217042630945 0 1 10 11 3 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
          · rcases e55 G with r7_11|b7_11
            · rcases e42 G with r5_6|b5_6
              · exact Or.inl (fast9 73668729276705 0 1 10 11 7 6 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
              · rcases e27 G with r2_11|b2_11
                · rcases e26 G with r2_10|b2_10
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 74248542488865 0 1 10 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 74148324402465 0 1 10 11 2 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 74080945473825 0 1 10 11 7 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 74217041525025 0 1 10 11 4 5 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 74182681450785 0 1 10 11 3 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 74218477746465 0 1 10 11 7 6 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
                              · exact Or.inr (fast10 167156705285665 0 1 7 6 3 2 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                  · exact Or.inr (fast10 9939432405025 0 1 7 6 5 4 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_0 G b0_8))
                · exact Or.inr (fast10 150676097558305 0 1 6 5 4 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
            · rcases e22 G with r2_6|b2_6
              · rcases e58 G with r9_10|b9_10
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 3575431694625 0 1 10 9 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 3575968196385 0 1 10 9 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_9 G r9_10) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 74182681450785 0 1 10 11 3 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 74079752189985 0 1 10 11 5 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_3 G r3_9) (r3_2 G) r2_6 (r6_0 G r0_6))
                        · exact Or.inr (fast10 148462423459105 0 1 4 3 2 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 74182681450785 0 1 10 11 3 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · exact Or.inr (fast10 148870445282320 1 4 3 2 8 9 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
              · exact Or.inr (fast10 150678022604065 0 1 4 3 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
      · rcases e22 G with r2_6|b2_6
        · rcases e55 G with r7_11|b7_11
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 73669297965345 0 1 10 11 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
            · rcases e21 G with r2_5|b2_5
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 74109800155425 0 1 10 11 5 9 8 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6) (r2_0 G r0_2))
                · rcases e46 G with r5_10|b5_10
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 3669919533345 0 1 10 5 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · rcases e9 G with r0_11|b0_11
                      · exact Or.inl (fast9 161630478423585 0 1 10 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 74217042630945 0 1 10 11 3 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                        · exact Or.inr (fast10 186333733937185 0 1 7 6 4 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 73668730328865 0 1 10 11 7 6 2 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_5 (r5_3 G r3_5) (r3_0 G r0_3))
                    · exact Or.inr (fast10 8350295498785 0 1 7 6 4 5 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
              · exact Or.inr (fast10 662304032545 0 1 7 6 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
          · rcases e21 G with r2_5|b2_5
            · rcases e1 G with r0_3|b0_3
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 73669835511585 0 1 10 11 3 5 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_2 G r2_5) r2_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e20 G with r2_4|b2_4
                  · rcases e46 G with r5_10|b5_10
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 126813208611105 0 1 10 5 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 3300267497505 0 1 10 5 4 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 3299701397025 0 1 10 7 6 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 3813935519265 0 1 10 5 4 2 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                              · rcases e26 G with r2_10|b2_10
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 3669919533345 0 1 10 5 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                  · rcases e42 G with r5_6|b5_6
                                    · rcases e31 G with r3_7|b3_7
                                      · exact Or.inl (fast9 3300806464545 0 1 10 2 4 5 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) r2_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 73669015541025 0 1 10 11 2 7 6 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_0 G r0_3))
                                        · rcases e41 G with r4_11|b4_11
                                          · exact Or.inl (fast9 73667403159585 0 1 10 11 4 5 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 76529338124065 0 1 4 11 10 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 74285763221025 0 1 10 11 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                      · exact Or.inr (fast10 149161618112545 0 1 4 5 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 7259904247585 0 1 4 6 7 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 106215950747425 0 1 4 6 7 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 74079718643745 0 1 10 11 5 9 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 111714117025825 0 1 4 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 167570833626145 0 1 4 2 3 9 8 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
              · exact Or.inr (fast10 113903942213665 0 1 4 6 7 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
            · exact Or.inr (fast10 662304032545 0 1 7 6 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e43 G with r5_7|b5_7
          · rcases e55 G with r7_11|b7_11
            · rcases e41 G with r4_11|b4_11
              · rcases e3 G with r0_5|b0_5
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 74248542488865 0 1 10 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 123146432055585 0 1 6 7 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 126445252806945 0 1 10 6 7 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 126445453347105 0 1 10 4 5 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_7 r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 74150739727905 0 1 10 11 3 2 9 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_5 G r5_9) r5_7 (r7_0 G r0_7))
                            · exact Or.inr (fast10 4834673784865 0 1 4 10 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 5061166204705 0 1 4 10 6 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 516279592225 0 1 7 6 2 3 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 57611231852560 1 4 11 10 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
            · rcases e40 G with r4_10|b4_10
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 162040531683105 0 1 10 4 5 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                · exact Or.inr (fast10 186332928501025 0 1 4 6 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 74330147030800 1 4 10 11 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
          · exact Or.inr (fast10 662872229665 0 1 4 5 7 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_297 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (r2_9 : G.red 2 9) (b1_4 : G.blue 1 4) (r3_5 : G.red 3 5) (b1_10 : G.blue 1 10) (r1_6 : G.red 1 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · exact Or.inl (fast9 111051805853985 0 1 6 7 10 11 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
  · rcases e33 G with r3_9|b3_9
    · rcases e37 G with r4_7|b4_7
      · exact Or.inl (fast9 550886537505 0 1 6 7 4 5 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 434923145505 0 1 6 7 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
        · rcases e59 G with r9_11|b9_11
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 92840069728545 0 1 6 10 11 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 123558748522785 0 1 6 7 5 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) r5_9 r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
              · rcases e9 G with r0_11|b0_11
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 158674404275745 0 1 6 7 9 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_5 r5_11 (r11_0 G r0_11))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 158690510403105 0 1 6 8 9 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 r5_11 (r11_0 G r0_11))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e3 G with r0_5|b0_5
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 158880561653025 0 1 6 7 2 3 5 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_9 r9_11 (r11_0 G r0_11))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 70712401884705 0 1 6 11 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_9 G r9_11) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 70802595677985 0 1 6 11 8 9 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_0 G r0_5))
                              · rcases e2 G with r0_4|b0_4
                                · exact Or.inl (fast9 70849839846945 0 1 6 11 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                · exact Or.inr (fast10 75881167624225 0 1 8 11 10 6 7 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_4 (b4_0 G b0_4))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 70849837500705 0 1 6 11 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 148731339538465 0 1 7 9 8 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e32 G with r3_8|b3_8
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 151139903558145 0 2 4 5 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 151045467555105 0 1 6 3 2 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 76375316373760 2 3 6 11 10 8 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 151114134872865 0 1 2 4 5 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 111070129304080 1 2 3 8 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_1 G b1_4))
                            · exact Or.inr (fast10 169760595788560 1 4 2 3 8 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                        · exact Or.inr (fast10 169768653094945 0 1 4 5 7 9 8 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 123490030094625 0 1 6 7 9 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 186106711048225 0 1 8 9 7 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e3 G with r0_5|b0_5
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 92908792342305 0 1 6 10 11 3 2 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_0 G r0_5))
              · rcases e20 G with r2_4|b2_4
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 413450917665 0 1 6 7 3 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 141098325407265 0 1 6 8 9 2 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_0 G r0_5))
                      · rcases e1 G with r0_3|b0_3
                        · rcases e55 G with r7_11|b7_11
                          · exact Or.inl (fast9 87962064283425 0 1 6 7 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 141082219279905 0 1 6 7 9 2 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_0 G r0_5))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 516525418785 0 1 6 7 5 3 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) r3_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 129965719364865 0 3 9 8 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 94848037814305 0 1 8 9 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 169905735489040 1 4 6 7 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 129743505622305 0 1 6 7 2 10 11 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_0 G r0_5))
                            · exact Or.inr (fast10 94848027765025 0 1 8 9 11 10 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 4412634802465 0 1 8 10 6 7 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 149096618939920 1 4 6 7 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                · rcases e31 G with r3_7|b3_7
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 516529608225 0 1 6 7 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 151046541299745 0 1 6 7 3 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 169905490296865 0 1 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 5524208265505 0 1 7 6 10 8 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 149096937702160 1 4 2 3 7 6 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
            · exact Or.inr (fast10 94847787139105 0 1 8 9 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
    · rcases e9 G with r0_11|b0_11
      · rcases e21 G with r2_5|b2_5
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 158764590204705 0 1 6 7 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
          · rcases e20 G with r2_4|b2_4
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 158690510403105 0 1 6 8 9 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 r5_11 (r11_0 G r0_11))
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 158674404275745 0 1 6 7 9 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_5 r5_11 (r11_0 G r0_11))
                · rcases e26 G with r2_10|b2_10
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 167126896764705 0 1 6 7 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 158330807219745 0 1 6 7 4 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_0 G r0_11))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 158330806240545 0 1 6 7 2 4 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_0 G r0_11))
                          · rcases e2 G with r0_4|b0_4
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 70849839846945 0 1 6 11 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                              · exact Or.inr (fast10 111276824469760 2 3 9 8 10 11 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_2 G b2_7))
                            · exact Or.inr (fast10 3661469738785 0 1 10 8 9 3 2 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 169759659423760 1 4 5 7 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 158330804143905 0 1 6 7 5 4 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 11503083358480 1 4 5 7 6 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_1 G b1_10))
            · rcases e8 G with r0_10|b0_10
              · rcases e42 G with r5_6|b5_6
                · exact Or.inl (fast9 150976744945185 0 1 6 5 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (fast10 11584118552080 1 7 6 5 4 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_1 G b1_10))
              · exact Or.inr (fast10 11584399570465 0 1 7 6 4 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 11584119535120 1 7 6 4 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_1 G b1_10))
      · rcases e21 G with r2_5|b2_5
        · rcases e31 G with r3_7|b3_7
          · rcases e20 G with r2_4|b2_4
            · exact Or.inl (fast9 105554248227105 0 1 6 7 3 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 589541955105 0 1 6 7 3 2 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 r5_9 (r9_8 G) (r8_0 G r0_8))
              · exact Or.inr (fast10 3961117902625 0 1 10 7 6 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 186334270677025 0 1 4 6 7 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186332865586465 0 1 4 5 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_298 (r0_2 : G.red 0 2) (_b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (r2_9 : G.red 2 9) (b1_4 : G.blue 1 4) (r3_5 : G.red 3 5) (_b1_10 : G.blue 1 10) (_b1_6 : G.blue 1 6) (r0_9 : G.red 0 9) (r7_10 : G.red 7 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e48 G with r6_8|b6_8
  · exact Or.inl (fast9 76520865411585 0 2 3 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
  · rcases e4 G with r0_6|b0_6
    · exact Or.inl (fast9 92978297206785 0 6 7 10 11 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
    · rcases e52 G with r7_8|b7_8
      · exact Or.inl (fast9 95212718273025 0 2 3 5 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e49 G with r6_9|b6_9
        · exact Or.inl (fast9 95178492752385 0 2 3 5 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
        · rcases e43 G with r5_7|b5_7
          · rcases e28 G with r3_4|b3_4
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 57794428434465 0 1 11 10 7 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 149054161170945 0 2 3 4 5 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 76520755311105 0 2 3 11 10 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 74286296889345 0 7 10 11 5 4 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 r7_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 130316442468385 0 1 4 5 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
            · rcases e27 G with r2_11|b2_11
              · rcases e24 G with r2_8|b2_8
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 93012619192065 0 5 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 92948233478400 2 6 7 10 11 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_9 (r9_8 G) (r8_2 G r2_8))
                    · exact Or.inr (fast10 361694332705 0 1 7 8 9 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                · rcases e19 G with r1_11|b1_11
                  · exact Or.inl (fast9 57794428434465 0 1 11 10 7 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 76486514061825 0 2 3 11 10 7 6 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 57196257244705 0 1 11 10 8 2 3 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 113286641304865 0 1 4 3 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
          · rcases e41 G with r4_11|b4_11
            · rcases e31 G with r3_7|b3_7
              · exact Or.inl (fast9 111670232297985 0 2 3 7 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
              · rcases e27 G with r2_11|b2_11
                · rcases e24 G with r2_8|b2_8
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 111670282617345 0 2 6 7 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 111703512729345 0 4 5 3 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 111338446221825 0 2 8 9 10 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 9458678920720 1 4 5 7 6 2 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                      · exact Or.inr (fast10 290004301345 0 1 8 9 6 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 654349395745 0 1 4 5 7 3 2 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                · exact Or.inr (fast10 113903505786145 0 1 7 3 2 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
            · exact Or.inr (fast10 113903510290465 0 1 7 5 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))

theorem b910_299 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (_b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (r2_9 : G.red 2 9) (b1_4 : G.blue 1 4) (r3_5 : G.red 3 5) (b1_10 : G.blue 1 10) (b1_6 : G.blue 1 6) (r0_9 : G.red 0 9) (b7_10 : G.blue 7 10) (r3_8 : G.red 3 8) (r6_10 : G.red 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · exact Or.inl (fast9 113475586118145 0 2 9 8 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
  · rcases e37 G with r4_7|b4_7
    · exact Or.inl (fast9 57794783289600 2 3 11 10 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_2 G r2_9))
    · rcases e21 G with r2_5|b2_5
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 76521117069825 0 2 3 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 111704381878785 0 2 7 6 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e3 G with r0_5|b0_5
            · rcases e53 G with r7_9|b7_9
              · exact Or.inl (fast9 95178744410625 0 2 3 5 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
              · rcases e9 G with r0_11|b0_11
                · rcases e31 G with r3_7|b3_7
                  · exact Or.inl (fast9 130362013397505 0 2 3 7 6 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 76486765720065 0 2 3 11 10 6 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 167486551437825 0 2 3 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 167486668419585 0 2 3 8 9 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 74320120738305 0 2 10 11 4 5 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 158690459530785 0 1 3 8 9 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 5061743026960 1 3 2 10 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))
                          · exact Or.inr (fast10 113905271898145 0 1 6 5 4 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                · rcases e13 G with r1_5|b1_5
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 111669219981345 0 1 5 6 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                    · exact Or.inr (fast10 186334560059425 0 1 4 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186334559076385 0 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e41 G with r4_11|b4_11
              · rcases e34 G with r3_10|b3_10
                · exact Or.inl (fast9 95210838454785 0 2 5 4 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_0 G r0_9))
                · exact Or.inr (fast10 4412955776545 0 1 8 10 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
              · rcases e33 G with r3_9|b3_9
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 95178744410625 0 2 3 5 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
                  · exact Or.inr (fast10 148804572086305 0 1 6 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 76375793043745 0 1 4 11 10 8 9 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_0 G b0_7))
      · rcases e33 G with r3_9|b3_9
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 95178744410625 0 2 3 5 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
          · rcases e11 G with r1_3|b1_3
            · rcases e27 G with r2_11|b2_11
              · rcases e34 G with r3_10|b3_10
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 148452692474145 0 1 3 8 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 88613772014625 0 1 3 2 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e31 G with r3_7|b3_7
                      · exact Or.inl (fast9 130362005010465 0 1 3 7 6 10 11 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_0 G r0_9))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 141098272373025 0 1 3 8 9 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
                        · exact Or.inr (fast10 92374553761825 0 1 8 10 11 4 5 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_0 G b0_7))
                · exact Or.inr (fast10 8352105194785 0 1 4 5 2 3 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
              · exact Or.inr (fast10 113905221436705 0 1 4 5 2 11 10 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
            · exact Or.inr (fast10 11585511039760 1 3 2 5 4 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_1 G b1_10))
        · exact Or.inr (fast10 10413689496865 0 1 4 5 2 3 9 8 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_0 G b0_7))

theorem b910_300 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (r2_9 : G.red 2 9) (b1_4 : G.blue 1 4) (r3_5 : G.red 3 5) (b1_10 : G.blue 1 10) (b1_6 : G.blue 1 6) (r0_9 : G.red 0 9) (b7_10 : G.blue 7 10) (r3_8 : G.red 3 8) (b6_10 : G.blue 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · rcases e19 G with r1_11|b1_11
    · exact Or.inl (fast9 53210357713185 0 1 11 3 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 151002464612865 0 2 4 5 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e53 G with r7_9|b7_9
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 123434516947200 2 3 8 9 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 509109031425 0 2 4 5 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
            · rcases e43 G with r5_7|b5_7
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 76486932836865 0 2 3 11 10 4 5 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 r7_9 (r9_0 G r0_9))
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 70877852094720 2 4 5 11 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 362395744545 0 1 3 8 9 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 57520190726400 2 3 11 10 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 637675057665 0 2 3 8 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                            · rcases e21 G with r2_5|b2_5
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 443542440225 0 1 5 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 7113886212880 1 3 2 6 7 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_1 G b1_5))
                              · exact Or.inr (fast10 10475598656545 0 1 3 2 5 4 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_0 G b0_6))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e46 G with r5_10|b5_10
                            · exact Or.inl (fast9 111703513854465 0 2 4 5 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e24 G with r2_8|b2_8
                              · rcases e2 G with r0_4|b0_4
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 123507699167745 0 2 3 8 9 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e5 G with r0_7|b0_7
                                    · exact Or.inl (fast9 70950983980545 0 4 5 11 3 2 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                    · exact Or.inr (fast10 167128543409185 0 1 3 2 6 4 5 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_0 G b0_7))
                                · exact Or.inr (fast10 9238568645665 0 1 3 2 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 11429035389985 0 1 3 2 8 9 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 11583649887265 0 1 3 2 5 4 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e13 G with r1_5|b1_5
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 71021582833185 0 1 5 11 3 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_3 G r3_11) (r3_2 G) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 11358443890465 0 1 4 8 9 3 2 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 11583614121505 0 1 5 4 6 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 10411172914465 0 1 4 5 2 3 9 8 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_0 G b0_6))
              · rcases e39 G with r4_9|b4_9
                · rcases e26 G with r2_10|b2_10
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 74182680809985 0 2 10 11 5 4 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 70877852094720 2 4 5 11 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6))
                      · exact Or.inr (fast10 129743852906785 0 1 4 5 7 10 11 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 105776462453025 0 1 9 8 3 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e57 G with r8_11|b8_11
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 123515802558720 2 3 6 7 9 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                            · exact Or.inr (fast10 9523103426320 1 4 5 7 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                          · exact Or.inr (fast10 94783394086945 0 1 9 8 11 10 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 167126745048865 0 1 7 5 4 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                    · exact Or.inr (fast10 7259655669520 1 4 5 7 6 10 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                · exact Or.inr (fast10 167569126653985 0 1 7 5 4 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
        · rcases e9 G with r0_11|b0_11
          · rcases e3 G with r0_5|b0_5
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 167486551437825 0 2 3 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 111703511757825 0 5 4 2 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 158690460513825 0 1 3 8 9 2 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 158772059473185 0 1 5 4 2 9 8 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 4833862558480 1 3 2 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                    · exact Or.inr (fast10 11284330776865 0 1 8 9 7 6 4 5 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 57610420682785 0 1 11 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
          · rcases e3 G with r0_5|b0_5
            · rcases e46 G with r5_10|b5_10
              · exact Or.inl (fast9 111703513854465 0 2 4 5 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 186106679590945 0 1 8 9 7 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 57610420682785 0 1 11 10 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
  · rcases e33 G with r3_9|b3_9
    · rcases e53 G with r7_9|b7_9
      · rcases e51 G with r6_11|b6_11
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 111671418036480 2 3 5 4 10 11 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_2 G r2_9))
          · rcases e13 G with r1_5|b1_5
            · exact Or.inl (fast9 123421626239265 0 1 5 9 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e31 G with r3_7|b3_7
              · rcases e2 G with r0_4|b0_4
                · exact Or.inl (fast9 123421632049665 0 2 3 9 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150978422649345 0 2 3 5 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 53357788031265 0 1 11 6 7 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 106207116276225 0 2 3 7 6 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 92910712273185 0 1 3 10 11 6 7 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 88615749169185 0 1 3 5 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 11017721976865 0 1 6 7 8 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_0 G b0_10))
                        · rcases e59 G with r9_11|b9_11
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 88169072593185 0 1 9 5 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 123508636004865 0 2 3 8 9 5 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 8828999775265 0 1 3 2 4 5 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 169904617894945 0 1 3 2 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 141100003111425 0 2 3 8 9 7 6 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_0 G r0_5))
                · exact Or.inr (fast10 4412637018145 0 1 8 10 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
        · rcases e39 G with r4_9|b4_9
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 70852084642305 0 2 3 11 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
            · rcases e34 G with r3_10|b3_10
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 53218944321825 0 1 11 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                · rcases e44 G with r5_8|b5_8
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 76446126074145 0 1 5 11 10 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 92911155229185 0 2 3 10 11 5 4 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_0 G r0_7))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e2 G with r0_4|b0_4
                            · exact Or.inl (fast9 443799908865 0 2 3 6 7 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_0 G r0_4))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 132229164798465 0 2 8 9 4 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                              · exact Or.inr (fast10 148436910613345 0 3 2 4 5 1 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) (b5_1 G b1_5) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 148462678312225 0 1 5 4 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 113455861631265 0 1 9 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 9523924522000 1 5 4 2 3 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 92908739311905 0 1 3 10 11 5 4 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_2 G r2_9) (r2_0 G r0_2))
                    · exact Or.inr (fast10 8828748117025 0 1 3 2 4 5 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
              · rcases e43 G with r5_7|b5_7
                · rcases e49 G with r6_9|b6_9
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 53218944321825 0 1 11 5 4 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150993878004225 0 2 3 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e44 G with r5_8|b5_8
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 148794856845825 0 2 3 8 9 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 237638813985 0 1 9 6 7 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) r5_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 499669021185 0 2 3 8 7 6 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 11219897915425 0 1 9 8 7 6 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 8811566167585 0 1 8 5 4 2 3 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 94558883510305 0 1 7 6 11 10 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                  · rcases e13 G with r1_5|b1_5
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 123514672941345 0 1 5 4 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 130395375096865 0 1 4 2 3 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                    · exact Or.inr (fast10 8349587629345 0 1 5 4 2 3 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                · exact Or.inr (fast10 167126745052705 0 1 7 5 4 2 3 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
          · rcases e1 G with r0_3|b0_3
            · rcases e34 G with r3_10|b3_10
              · rcases e11 G with r1_3|b1_3
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 92842317852705 0 1 3 10 11 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 581267634465 0 1 3 5 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 95176484140065 0 1 3 2 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 362796824865 0 1 3 8 9 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                            · rcases e9 G with r0_11|b0_11
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 158699050447905 0 1 3 2 9 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 158674891256865 0 1 3 2 9 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 158674890273825 0 1 3 2 9 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 167470982771745 0 1 3 2 9 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e6 G with r0_8|b0_8
                                            · exact Or.inl (fast9 88551226094625 0 1 3 2 11 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                            · exact Or.inr (fast10 95220305231905 0 1 7 6 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 95138704064545 0 1 7 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 150978308355105 0 1 3 2 9 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_7 G r7_9) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 11584399693345 0 1 7 6 3 2 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 186333733979425 0 1 7 6 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 132231742162465 0 1 8 9 4 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 167569126653985 0 1 7 5 4 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                · exact Or.inr (fast10 148806272557840 1 3 2 4 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
              · exact Or.inr (fast10 76528315033360 1 7 6 11 10 3 2 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_4 b4_9 (b9_8 G) (b8_1 G b1_8))
            · exact Or.inr (fast10 6005488920865 0 1 6 7 10 8 9 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
      · rcases e34 G with r3_10|b3_10
        · rcases e11 G with r1_3|b1_3
          · rcases e27 G with r2_11|b2_11
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 88613772014625 0 1 3 2 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 95176484140065 0 1 3 2 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e1 G with r0_3|b0_3
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 123506088556065 0 1 3 8 9 2 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 551172847905 0 1 3 6 7 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e3 G with r0_5|b0_5
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 57829419405825 0 2 11 10 3 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e41 G with r4_11|b4_11
                              · exact Or.inl (fast9 123506089539105 0 1 3 8 9 2 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 92938806769185 0 1 3 10 11 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e10 G with r1_2|b1_2
                                    · exact Or.inl (fast9 148730431955745 0 1 2 9 8 3 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                    · exact Or.inr (fast10 167488273384225 0 1 2 8 9 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 3742326495265 0 1 10 6 7 9 8 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_0 G b0_4))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 88615744975905 0 1 3 2 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 132302178892065 0 1 3 8 9 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                · exact Or.inr (fast10 8067083733025 0 1 6 7 9 8 10 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_2 G b2_10) b2_4 (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 76383370412065 0 1 6 11 10 7 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 3661040879905 0 1 10 8 9 7 6 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_0 G b0_4))
                  · exact Or.inr (fast10 8067073222945 0 1 6 7 9 8 10 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 129965719376385 0 2 9 8 3 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
              · exact Or.inr (fast10 148804561668385 0 1 6 7 9 8 10 11 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_4 (b4_0 G b0_4))
          · rcases e41 G with r4_11|b4_11
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 93011819508225 0 2 3 10 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
              · exact Or.inr (fast10 11504226411280 1 3 2 4 5 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_1 G b1_10))
            · exact Or.inr (fast10 95221690147600 1 3 2 4 11 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))
        · rcases e13 G with r1_5|b1_5
          · rcases e57 G with r8_11|b8_11
            · rcases e2 G with r0_4|b0_4
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 132310766272545 0 1 5 3 9 8 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 130395210269985 0 1 5 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 106173004019745 0 1 5 6 7 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 151075477800225 0 1 5 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 11284322424865 0 1 8 9 7 6 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 11211029059600 1 8 9 7 6 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_1 G b1_10))
              · exact Or.inr (fast10 8067073345825 0 1 6 7 9 8 10 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_0 G b0_4))
            · exact Or.inr (fast10 111633078829840 1 4 2 3 10 11 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6))
          · exact Or.inr (fast10 7260761969680 1 5 4 2 3 10 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_8 G) (b8_1 G b1_8))
    · rcases e19 G with r1_11|b1_11
      · rcases e46 G with r5_10|b5_10
        · exact Or.inl (fast9 57754430499105 0 1 11 10 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
        · exact Or.inr (fast10 5060316006160 1 6 7 10 5 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
      · exact Or.inr (fast10 186333448660240 1 7 6 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))

theorem b910_301 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (r2_9 : G.red 2 9) (b1_4 : G.blue 1 4) (r3_5 : G.red 3 5) (b1_10 : G.blue 1 10) (b1_6 : G.blue 1 6) (r0_9 : G.red 0 9) (b7_10 : G.blue 7 10) (b3_8 : G.blue 3 8) (_r2_5 : G.red 2 5) (r2_7 : G.red 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e50 G with r6_10|b6_10
  · rcases e52 G with r7_8|b7_8
    · exact Or.inl (fast9 76521117069825 0 2 3 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
    · rcases e3 G with r0_5|b0_5
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 95210956665345 0 2 3 5 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e53 G with r7_9|b7_9
          · exact Or.inl (fast9 95178744410625 0 2 3 5 11 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_0 G r0_9))
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167264937592065 0 9 5 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e13 G with r1_5|b1_5
              · exact Or.inl (fast9 94560268077345 0 1 5 3 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
              · exact Or.inr (fast10 186334559076385 0 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 111670029976065 0 2 7 6 10 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
        · rcases e9 G with r0_11|b0_11
          · exact Or.inl (fast9 167264937592065 0 9 5 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
          · exact Or.inr (fast10 186116085055585 0 5 4 9 8 1 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
  · rcases e9 G with r0_11|b0_11
    · rcases e48 G with r6_8|b6_8
      · exact Or.inl (fast9 158481415960065 0 9 8 6 7 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_11 (r11_0 G r0_11))
      · rcases e38 G with r4_8|b4_8
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 88614644417025 0 2 7 6 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e26 G with r2_10|b2_10
            · exact Or.inl (fast9 74320120861185 0 2 10 11 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 158481614407425 0 9 8 4 5 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
              · exact Or.inr (fast10 113293808277520 1 4 5 7 6 11 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_1 G b1_8))
        · rcases e27 G with r2_11|b2_11
          · rcases e52 G with r7_8|b7_8
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 70813429543425 0 2 3 11 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
              · rcases e20 G with r2_4|b2_4
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 158701059060225 0 2 3 5 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_0 G r0_11))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 158837898228225 0 2 3 6 7 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                      · rcases e42 G with r5_6|b5_6
                        · exact Or.inl (fast9 71023564173825 0 2 3 11 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 654719730465 0 1 2 3 5 4 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 158837898216225 0 1 2 6 7 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 167560640201505 0 1 2 7 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 r7_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 158627641067265 0 4 5 9 8 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 8827040326945 0 1 7 6 2 3 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 167277170288385 0 9 8 7 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 169343990444560 1 2 3 8 4 5 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 158627640936225 0 1 5 9 8 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 8820154984225 0 1 5 4 8 3 2 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 167277172385025 0 9 8 7 2 3 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 8811569366305 0 1 8 3 2 4 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · rcases e10 G with r1_2|b1_2
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 95176484143905 0 1 2 3 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                · rcases e26 G with r2_10|b2_10
                  · rcases e37 G with r4_7|b4_7
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 620494209825 0 1 2 3 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 87963235468065 0 1 2 3 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 158331693318945 0 1 2 3 5 4 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 158331091452705 0 1 2 6 7 4 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_0 G r0_11))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 93011819127585 0 1 2 10 11 3 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 88581559763745 0 1 2 3 11 5 4 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 r7_9 (r9_0 G r0_9))
                                  · exact Or.inr (fast10 167561610330145 0 1 4 5 8 9 7 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                              · exact Or.inr (fast10 8827041309985 0 1 7 6 2 3 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e1 G with r0_3|b0_3
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 123798142870305 0 1 2 4 5 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 92947394618145 0 1 2 10 11 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 443547685665 0 1 2 7 6 9 8 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) (r3_0 G r0_3))
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 88444523004705 0 1 2 3 11 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                  · rcases e59 G with r9_11|b9_11
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 158881163526945 0 1 2 3 5 7 6 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 (r7_6 G) r6_9 r9_11 (r11_0 G r0_11))
                                      · rcases e17 G with r1_9|b1_9
                                        · exact Or.inl (fast9 148640232740385 0 1 9 5 4 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 94784150044705 0 1 9 8 11 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
                                    · exact Or.inr (fast10 132378026770465 0 1 4 5 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 92947394618145 0 1 2 10 11 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 88581393629985 0 1 2 3 11 6 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
                                    · rcases e22 G with r2_6|b2_6
                                      · rcases e58 G with r9_10|b9_10
                                        · exact Or.inl (fast9 132559876154145 0 1 2 4 5 3 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_0 G r0_9))
                                        · rcases e13 G with r1_5|b1_5
                                          · exact Or.inl (fast9 148435230561825 0 1 5 7 6 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 167651199680545 0 1 5 4 7 6 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 92977460896545 0 1 2 10 11 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                        · exact Or.inr (fast10 167170697020705 0 1 4 3 2 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                  · rcases e4 G with r0_6|b0_6
                                    · rcases e59 G with r9_11|b9_11
                                      · rcases e55 G with r7_11|b7_11
                                        · exact Or.inl (fast9 123559922909985 0 1 2 3 5 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_9 r9_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 113912603410465 0 1 4 5 7 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 151158526246945 0 1 4 5 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 130396721446945 0 1 4 5 7 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                              · exact Or.inr (fast10 113548259295265 0 1 6 9 8 11 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e24 G with r2_8|b2_8
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 158763473974305 0 1 3 2 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 158690459542305 0 1 2 8 9 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 106172758033185 0 1 2 7 6 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                                  · exact Or.inr (fast10 113903690555425 0 1 4 7 6 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 106172758033185 0 1 2 7 6 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 113285215267105 0 1 4 7 6 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                          · rcases e24 G with r2_8|b2_8
                            · rcases e33 G with r3_9|b3_9
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 167495137773345 0 1 5 3 9 8 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 94598923067425 0 1 5 4 11 10 6 7 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_0 G b0_3))
                              · exact Or.inr (fast10 76521117294625 0 1 4 11 10 6 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                            · exact Or.inr (fast10 75902642006305 0 1 4 11 10 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                      · rcases e57 G with r8_11|b8_11
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 92865791300385 0 1 2 10 11 8 9 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_0 G r0_3))
                          · rcases e49 G with r6_9|b6_9
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 130395212366625 0 1 2 3 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 6619676584225 0 1 6 7 8 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 8066821564705 0 1 7 6 9 8 10 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e4 G with r0_6|b0_6
                            · rcases e13 G with r1_5|b1_5
                              · exact Or.inl (fast9 94560301631265 0 1 5 3 11 10 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_2 G r2_10) r2_7 (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 131970002801680 1 5 4 2 3 8 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                            · exact Or.inr (fast10 131969749046305 0 1 4 2 3 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 113272297138465 0 1 6 7 8 11 10 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e42 G with r5_6|b5_6
                      · rcases e57 G with r8_11|b8_11
                        · exact Or.inl (fast9 158846234395425 0 1 2 7 6 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 158481696982785 0 9 8 5 6 7 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_5 G r5_8) r5_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_0 G r0_11))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e5 G with r0_7|b0_7
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 167607967679265 0 1 2 7 6 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_5 G r5_6) r5_9 r9_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 158330838811425 0 1 2 7 6 5 4 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_0 G r0_11))
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 88549932164865 0 7 6 5 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 5541641877025 0 1 6 7 10 2 3 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 8820407625505 0 1 4 5 8 3 2 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 8819552004385 0 1 4 5 8 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                      · rcases e6 G with r0_8|b0_8
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 88549347509025 0 1 2 3 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 11438089668880 1 7 6 5 4 9 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_1 G b1_10))
                        · exact Or.inr (fast10 7741229996065 0 1 4 5 6 7 10 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 8818703034145 0 1 6 7 8 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
              · rcases e42 G with r5_6|b5_6
                · rcases e41 G with r4_11|b4_11
                  · rcases e46 G with r5_10|b5_10
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 158331125117985 0 1 3 2 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_0 G r0_11))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 141356809278465 0 6 7 2 3 5 4 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_0 G r0_9))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 158468564071425 0 9 3 2 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_0 G r0_11))
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 123799015391745 0 2 7 6 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 132313346229025 0 1 2 3 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 113612774060560 1 2 3 8 9 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_1 G b1_4))
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 158468564071425 0 9 3 2 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 9095288861200 1 2 3 9 8 4 5 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 158743403726625 0 1 5 6 7 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 148452955206160 1 2 3 8 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_1 G b1_5))
                    · exact Or.inr (fast10 169687296520720 1 2 3 8 9 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_1 G b1_10))
                · rcases e59 G with r9_11|b9_11
                  · rcases e41 G with r4_11|b4_11
                    · rcases e19 G with r1_11|b1_11
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 52778862143265 0 1 11 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                        · rcases e58 G with r9_10|b9_10
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 57518209796385 0 1 11 10 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 11358451413520 1 2 3 8 9 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_1 G b1_10))
                          · exact Or.inr (fast10 6959870390800 1 2 3 8 9 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_1 G b1_4))
                      · exact Or.inr (fast10 185836916519440 1 2 3 8 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                    · exact Or.inr (fast10 169343421264400 1 2 3 8 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                  · exact Or.inr (fast10 113610619236880 1 2 3 8 9 11 10 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_1 G b1_4))
          · rcases e4 G with r0_6|b0_6
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 106172438303745 0 6 7 2 3 11 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_0 G r0_9))
              · exact Or.inr (fast10 132167569135120 1 4 9 8 3 2 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
            · exact Or.inr (fast10 131961159112225 0 1 4 8 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
    · rcases e49 G with r6_9|b6_9
      · rcases e20 G with r2_4|b2_4
        · rcases e44 G with r5_8|b5_8
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 53429400913185 0 1 11 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 151003339948545 0 2 7 6 9 8 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) r5_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 150930039271680 2 7 6 9 8 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_2 G r2_10))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 53285918941440 2 3 11 5 4 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
                  · exact Or.inr (fast10 185844107671585 0 1 7 6 4 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 95041589756160 2 4 5 3 11 10 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
            · exact Or.inr (fast10 186398164713505 0 1 7 6 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 185852697605665 0 1 7 6 4 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e20 G with r2_4|b2_4
        · rcases e43 G with r5_7|b5_7
          · rcases e26 G with r2_10|b2_10
            · rcases e44 G with r5_8|b5_8
              · rcases e28 G with r3_4|b3_4
                · exact Or.inl (fast9 74320121844225 0 2 10 11 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                · exact Or.inr (fast10 186253521928225 0 1 4 3 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186253526106145 0 1 4 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186186899617825 0 1 4 6 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186334308401185 0 1 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 186324405670945 0 1 4 2 3 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_302 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (r2_9 : G.red 2 9) (b1_4 : G.blue 1 4) (r3_5 : G.red 3 5) (b1_10 : G.blue 1 10) (b1_6 : G.blue 1 6) (r0_9 : G.red 0 9) (b7_10 : G.blue 7 10) (b3_8 : G.blue 3 8) (r2_5 : G.red 2 5) (b2_7 : G.blue 2 7) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · rcases e41 G with r4_11|b4_11
    · rcases e38 G with r4_8|b4_8
      · exact Or.inl (fast9 151002464858625 0 2 3 5 9 8 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e42 G with r5_6|b5_6
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 71023564173825 0 2 3 11 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e33 G with r3_9|b3_9
            · rcases e48 G with r6_8|b6_8
              · exact Or.inl (fast9 150929553764865 0 2 3 9 8 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 150909421105665 0 2 3 9 7 6 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e20 G with r2_4|b2_4
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 150839258207265 0 1 9 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 150929452511745 0 2 3 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 150770656031745 0 9 3 2 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_3 G r3_9) (r3_2 G) r2_4 (r4_5 G) r5_6 r6_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 169343987111440 1 4 5 8 3 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_1 G b1_10))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 53396197377825 0 1 11 7 6 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_0 G r0_9))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 63084485183265 0 1 11 4 5 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 53364974188065 0 1 11 4 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                          · exact Or.inr (fast10 129787620447265 0 1 4 2 3 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_0 G b0_8))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 150929452511745 0 2 3 9 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 150976697152545 0 1 3 2 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 185845505336080 1 3 2 4 5 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 370502367265 0 1 6 7 9 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
            · rcases e19 G with r1_11|b1_11
              · rcases e46 G with r5_10|b5_10
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 53429516911905 0 1 11 3 2 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 53397304657185 0 1 11 3 2 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_6 (r6_7 G) r7_9 (r9_0 G r0_9))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 53364976403745 0 1 11 3 2 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 53429400913185 0 1 11 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 63084485183265 0 1 11 4 5 9 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 3343222588705 0 1 10 3 2 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 129786731272225 0 1 4 6 7 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_0 G b0_8))
                      · rcases e55 G with r7_11|b7_11
                        · exact Or.inl (fast9 53396197373985 0 1 11 7 6 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_0 G r0_9))
                        · exact Or.inr (fast10 169696422937360 1 4 2 3 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 4834425206800 1 4 5 10 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6))
              · exact Or.inr (fast10 186333985400080 1 4 6 7 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
        · rcases e57 G with r8_11|b8_11
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 123798142989345 0 1 3 2 5 4 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 151075477931265 0 4 5 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_0 G r0_10))
              · exact Or.inr (fast10 3317738133025 0 1 10 8 3 2 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 169360563009040 1 4 5 6 7 2 3 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_1 G b1_10))
    · rcases e17 G with r1_9|b1_9
      · rcases e42 G with r5_6|b5_6
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 150856436577825 0 1 9 8 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
          · exact Or.inr (fast10 169351407227920 1 6 7 2 3 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
        · exact Or.inr (fast10 169334831330320 1 8 3 2 7 6 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
      · exact Or.inr (fast10 169476843128080 1 9 8 3 2 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_1 G b1_10))
  · rcases e59 G with r9_11|b9_11
    · rcases e13 G with r1_5|b1_5
      · rcases e41 G with r4_11|b4_11
        · rcases e42 G with r5_6|b5_6
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 71023564173825 0 2 3 11 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e58 G with r9_10|b9_10
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 76281176666625 0 2 3 11 10 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_0 G r0_7))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 130085972904225 0 1 5 4 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 97375501969185 0 1 5 4 11 3 2 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_0 G r0_9))
                    · exact Or.inr (fast10 11438370687265 0 1 7 6 4 9 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 11649360819745 0 1 4 6 7 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 11035469907745 0 1 4 5 6 7 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 169339404174625 0 1 8 3 2 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 11035468924705 0 1 5 4 6 7 2 3 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_0 G b0_10))
    · exact Or.inr (fast10 169905735361825 0 1 6 7 2 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_303 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (r2_9 : G.red 2 9) (b1_4 : G.blue 1 4) (r3_5 : G.red 3 5) (b1_10 : G.blue 1 10) (b1_6 : G.blue 1 6) (b0_9 : G.blue 0 9) (r7_11 : G.red 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e34 G with r3_10|b3_10
  · rcases e48 G with r6_8|b6_8
    · rcases e21 G with r2_5|b2_5
      · exact Or.inl (fast9 74248551932160 2 3 10 11 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
      · rcases e1 G with r0_3|b0_3
        · exact Or.inl (fast9 132166428168705 0 2 9 8 6 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
        · exact Or.inr (fast10 727833715585 0 3 2 5 4 6 7 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e41 G with r4_11|b4_11
      · rcases e52 G with r7_8|b7_8
        · rcases e50 G with r6_10|b6_10
          · exact Or.inl (fast9 76521120211200 2 3 5 11 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 70813429543425 0 2 3 11 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
            · rcases e21 G with r2_5|b2_5
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 113455860648225 0 1 9 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 111705390792960 2 5 4 3 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 109506369757440 2 3 10 5 4 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 74111964422400 2 3 10 11 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
                        · exact Or.inr (fast10 9522000581665 0 1 6 2 3 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 113975681565985 0 1 4 3 2 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_6 G b6_10) b6_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e32 G with r3_8|b3_8
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 92908740294945 0 1 3 10 11 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                  · exact Or.inr (fast10 9522065585185 0 1 3 2 5 4 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 726728541985 0 1 7 6 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e3 G with r0_5|b0_5
          · rcases e17 G with r1_9|b1_9
            · exact Or.inl (fast9 129948540490785 0 1 9 2 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 129950831105025 0 5 9 2 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 129965720359425 0 2 9 8 3 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                · rcases e27 G with r2_11|b2_11
                  · rcases e21 G with r2_5|b2_5
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 92947394998785 0 2 3 10 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 92910470050305 0 2 3 10 11 7 6 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 53218949743905 0 1 11 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                            · rcases e43 G with r5_7|b5_7
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 59375902282785 0 1 11 2 3 10 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 57176879027745 0 1 11 10 3 2 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_0 G r0_5))
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 57724368214305 0 1 11 10 3 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 57690010179105 0 1 11 10 3 2 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                        · exact Or.inr (fast10 726730761505 0 1 7 6 2 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 6223512700705 0 1 4 5 10 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e57 G with r8_11|b8_11
                                  · rcases e28 G with r3_4|b3_4
                                    · exact Or.inl (fast9 52777725752865 0 1 11 7 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 111630504444705 0 1 2 3 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                      · exact Or.inr (fast10 727869375265 0 1 2 3 4 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 74378254876705 0 1 10 11 8 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 727296739105 0 1 4 5 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 94559134052865 0 2 6 7 11 10 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e26 G with r2_10|b2_10
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e54 G with r7_10|b7_10
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 92938807161345 0 2 3 10 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                      · rcases e11 G with r1_3|b1_3
                                        · exact Or.inl (fast9 148435773699105 0 1 3 2 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                        · rcases e24 G with r2_8|b2_8
                                          · exact Or.inl (fast9 91848957108480 2 3 10 7 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8))
                                          · rcases e13 G with r1_5|b1_5
                                            · exact Or.inl (fast9 111052690835745 0 1 5 3 10 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                            · exact Or.inr (fast10 719561446945 0 1 5 4 3 2 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_0 G b0_9))
                                    · exact Or.inr (fast10 57901897449505 0 1 11 10 7 6 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 57211553738785 0 1 11 10 5 4 3 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 9522815264545 0 1 7 6 4 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · rcases e46 G with r5_10|b5_10
                              · rcases e43 G with r5_7|b5_7
                                · rcases e13 G with r1_5|b1_5
                                  · rcases e44 G with r5_8|b5_8
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 129743532886305 0 1 5 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e33 G with r3_9|b3_9
                                        · exact Or.inl (fast9 95107759241505 0 1 5 4 11 10 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 57885002340385 0 1 11 10 8 7 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_0 G b0_9))
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 113525920925985 0 1 5 9 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 711224157985 0 1 4 5 8 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                  · rcases e37 G with r4_7|b4_7
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 127545053295105 0 2 3 10 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e44 G with r5_8|b5_8
                                        · exact Or.inl (fast9 74321732378880 2 3 10 11 4 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_5 G r5_7) r5_8 (r8_9 G) (r9_2 G r2_9))
                                        · rcases e28 G with r3_4|b3_4
                                          · rcases e51 G with r6_11|b6_11
                                            · exact Or.inl (fast9 131942847885825 0 2 3 4 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                            · rcases e20 G with r2_4|b2_4
                                              · rcases e26 G with r2_10|b2_10
                                                · rcases e53 G with r7_9|b7_9
                                                  · rcases e38 G with r4_8|b4_8
                                                    · exact Or.inl (fast9 92938807161345 0 2 3 10 11 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                                    · rcases e5 G with r0_7|b0_7
                                                      · exact Or.inl (fast9 92911156212225 0 2 3 10 11 4 5 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                                      · exact Or.inr (fast10 132667837513825 0 7 6 4 5 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                  · exact Or.inr (fast10 711224157985 0 1 4 5 8 3 2 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                                · exact Or.inr (fast10 167147414447905 0 1 4 5 8 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                                              · exact Or.inr (fast10 719561450785 0 1 5 4 2 3 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_0 G b0_9))
                                          · exact Or.inr (fast10 728117827105 0 1 5 4 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 727295756065 0 1 5 4 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 727296739105 0 1 4 5 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 4024489576225 0 1 10 5 4 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 726728541985 0 1 7 6 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 111777362773825 0 6 7 1 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_1 G b1_7) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e19 G with r1_11|b1_11
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 57724368214305 0 1 11 10 3 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
              · rcases e22 G with r2_6|b2_6
                · rcases e27 G with r2_11|b2_11
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 53356384250145 0 1 11 4 5 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e51 G with r6_11|b6_11
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 53364974184225 0 1 11 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 53356384373025 0 1 11 3 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 109471292924160 2 3 10 7 6 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 57690007034145 0 1 11 10 3 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                · exact Or.inr (fast10 5524463126305 0 1 6 7 10 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 94588948283425 0 1 7 6 11 10 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) b3_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 3317739116065 0 1 10 8 3 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 132667295421985 0 1 6 4 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 3317168703265 0 1 10 8 7 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 132668656386145 0 5 4 6 7 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · rcases e42 G with r5_6|b5_6
        · rcases e23 G with r2_7|b2_7
          · rcases e3 G with r0_5|b0_5
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 105761297421345 0 1 9 2 3 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 70958604890625 0 2 3 11 7 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 95211426443520 2 7 6 5 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_2 G r2_9))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e26 G with r2_10|b2_10
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 92940417380865 0 2 3 10 11 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 111052697121825 0 1 3 2 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 94559134052865 0 2 6 7 11 10 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 132667329098785 0 1 3 2 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e22 G with r2_6|b2_6
                                · rcases e31 G with r3_7|b3_7
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 53430557548800 2 3 11 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                                    · rcases e10 G with r1_2|b1_2
                                      · exact Or.inl (fast9 111052697125665 0 1 2 3 10 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_0 G r0_5))
                                      · rcases e50 G with r6_10|b6_10
                                        · rcases e57 G with r8_11|b8_11
                                          · exact Or.inl (fast9 111631376843265 0 2 7 6 10 11 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                                          · rcases e53 G with r7_9|b7_9
                                            · exact Or.inl (fast9 76418047291905 0 2 3 11 10 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                            · exact Or.inr (fast10 169841881526800 1 2 3 4 6 7 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_1 G b1_10))
                                        · exact Or.inr (fast10 113295197815585 0 1 2 3 4 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_0 G b0_8))
                                  · exact Or.inr (fast10 132668402839585 0 1 3 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 132667329098785 0 1 3 2 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 88689045025825 0 1 3 2 11 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_4 G b4_11) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 95283900090145 0 1 6 4 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 726728541985 0 1 7 6 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 76594167349345 0 5 4 11 10 1 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e11 G with r1_3|b1_3
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 70370194897185 0 1 3 11 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
              · exact Or.inr (fast10 132668369274145 0 1 6 7 2 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 74321564279040 2 3 10 11 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_2 G r2_9))
              · exact Or.inr (fast10 727301174305 0 1 3 2 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 132668122857505 0 1 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
  · rcases e20 G with r2_4|b2_4
    · rcases e48 G with r6_8|b6_8
      · exact Or.inl (fast9 53284530888960 2 3 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4))
      · rcases e21 G with r2_5|b2_5
        · rcases e22 G with r2_6|b2_6
          · rcases e41 G with r4_11|b4_11
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 53221243756800 2 3 11 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
              · rcases e46 G with r5_10|b5_10
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 123435369242880 2 3 8 9 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 88550472548865 0 2 6 7 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 123443957080320 2 3 5 9 8 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                      · rcases e13 G with r1_5|b1_5
                        · rcases e9 G with r0_11|b0_11
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 167127750296865 0 1 5 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 158331942753825 0 1 5 4 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                              · rcases e27 G with r2_11|b2_11
                                · rcases e24 G with r2_8|b2_8
                                  · exact Or.inl (fast9 158628295214625 0 1 5 9 8 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 7324328753185 0 1 4 6 7 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 113294946026785 0 1 4 3 2 11 10 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_8 (b8_0 G b0_8))
                          · rcases e44 G with r5_8|b5_8
                            · rcases e23 G with r2_7|b2_7
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 88512417499425 0 1 5 4 11 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 105555132963105 0 1 5 4 3 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 186187705188385 0 1 7 6 9 8 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 185853234345505 0 1 4 6 7 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 185848408932385 0 1 7 6 4 5 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e31 G with r3_7|b3_7
                          · rcases e9 G with r0_11|b0_11
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 158538101970465 0 1 9 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 158331943859745 0 1 3 5 4 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e54 G with r7_10|b7_10
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 113548352037120 2 3 5 9 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6))
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 167471348724225 0 2 3 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e10 G with r1_2|b1_2
                                        · exact Or.inl (fast9 164928094225185 0 1 2 3 7 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                                        · exact Or.inr (fast10 111770232439585 0 1 2 3 10 11 8 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) b6_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 8424128806945 0 1 5 4 6 7 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 185849227804705 0 1 5 4 6 7 8 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_3 G b3_8) b3_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 9523640430625 0 1 5 4 6 7 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 123435369242880 2 3 8 9 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                  · exact Or.inr (fast10 8423309934625 0 1 7 6 4 5 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 123443956834560 2 4 5 9 8 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
              · exact Or.inr (fast10 113976419909665 0 1 7 6 4 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_3 G b3_10) b3_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e57 G with r8_11|b8_11
            · rcases e46 G with r5_10|b5_10
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 88184276412705 0 1 9 8 11 3 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) r3_5 (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e13 G with r1_5|b1_5
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 123516971123745 0 1 5 2 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e23 G with r2_7|b2_7
                      · rcases e41 G with r4_11|b4_11
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 88512417499425 0 1 5 4 11 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e30 G with r3_6|b3_6
                            · exact Or.inl (fast9 87963198581025 0 1 5 4 11 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 94560268077345 0 1 5 3 11 10 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 106132940282145 0 1 5 4 3 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 106134349285665 0 1 5 6 7 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 9522030802465 0 1 4 5 6 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 76592286230305 0 1 4 11 10 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 9523352008225 0 1 4 6 7 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 9522029819425 0 1 5 4 6 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 6223546246945 0 1 4 5 10 3 2 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_6 b6_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 149159986554145 0 1 4 6 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 9521998362145 0 1 6 4 5 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
    · exact Or.inr (fast10 9522815268385 0 1 7 6 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_304 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (r2_9 : G.red 2 9) (b1_4 : G.blue 1 4) (r3_5 : G.red 3 5) (b1_10 : G.blue 1 10) (b1_6 : G.blue 1 6) (b0_9 : G.blue 0 9) (b7_11 : G.blue 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e3 G with r0_5|b0_5
  · rcases e32 G with r3_8|b3_8
    · rcases e20 G with r2_4|b2_4
      · rcases e42 G with r5_6|b5_6
        · rcases e54 G with r7_10|b7_10
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 148452953567745 0 2 3 8 6 7 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 53210359809825 0 1 11 3 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 111704586481920 2 4 5 7 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9))
                · exact Or.inr (fast10 132668911255585 0 1 6 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · rcases e19 G with r1_11|b1_11
            · exact Or.inl (fast9 53210359809825 0 1 11 3 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
            · rcases e46 G with r5_10|b5_10
              · rcases e1 G with r0_3|b0_3
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 148640234837025 0 1 9 2 4 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 151002464612865 0 2 4 5 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 92938800490785 0 1 5 10 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · exact Or.inr (fast10 132668942712865 0 1 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 111704100860160 2 7 6 5 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9))
                  · exact Or.inr (fast10 132668402443105 0 3 2 7 6 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_7 (b7_6 G) (b6_1 G b1_6) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 62299665989665 0 1 11 7 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 132668943695905 0 1 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
      · rcases e26 G with r2_10|b2_10
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 148794856453665 0 1 3 8 9 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast9 74174095184385 0 2 10 11 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
            · exact Or.inr (fast10 148806020899600 1 3 2 4 9 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_1 G b1_6))
        · rcases e33 G with r3_9|b3_9
          · rcases e38 G with r4_8|b4_8
            · rcases e34 G with r3_10|b3_10
              · rcases e42 G with r5_6|b5_6
                · rcases e31 G with r3_7|b3_7
                  · rcases e1 G with r0_3|b0_3
                    · exact Or.inl (fast9 225609880065 0 2 9 8 4 5 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                    · exact Or.inr (fast10 92373590255905 0 1 8 10 11 7 6 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 132668855637025 0 1 4 2 3 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 132668943695905 0 1 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 9522815268385 0 1 7 6 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 95284974061345 0 1 6 7 11 10 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) b2_4 b4_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 113938301949985 0 1 4 6 7 11 10 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_9 (b9_0 G b0_9))
    · rcases e21 G with r2_5|b2_5
      · rcases e26 G with r2_10|b2_10
        · rcases e28 G with r3_4|b3_4
          · rcases e22 G with r2_6|b2_6
            · rcases e44 G with r5_8|b5_8
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 111051808469505 0 2 6 7 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) (r5_0 G r0_5))
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 111256842826785 0 1 9 2 10 11 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) r2_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) (r5_0 G r0_5))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e19 G with r1_11|b1_11
                      · exact Or.inl (fast9 52778578037025 0 1 11 3 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 57829141520640 2 3 11 10 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_2 G r2_9))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 150651117400320 2 6 7 8 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) r7_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10))
                              · rcases e13 G with r1_5|b1_5
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150634253809185 0 1 5 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e58 G with r9_10|b9_10
                                    · exact Or.inl (fast9 113799456905505 0 1 5 4 3 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · rcases e23 G with r2_7|b2_7
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 150920895033600 2 6 8 9 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10))
                                        · rcases e46 G with r5_10|b5_10
                                          · rcases e6 G with r0_8|b0_8
                                            · exact Or.inl (fast9 95146413672225 0 1 5 3 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_0 G r0_8))
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 57683966173440 2 3 11 10 5 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7))
                                              · rcases e42 G with r5_6|b5_6
                                                · rcases e10 G with r1_2|b1_2
                                                  · rcases e4 G with r0_6|b0_6
                                                    · exact Or.inl (fast9 94560305824545 0 1 2 3 11 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) (r6_0 G r0_6))
                                                    · rcases e5 G with r0_7|b0_7
                                                      · exact Or.inl (fast9 94560557482785 0 1 2 3 11 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_6 (r6_7 G) (r7_0 G r0_7))
                                                      · rcases e1 G with r0_3|b0_3
                                                        · exact Or.inl (fast9 148435485365025 0 1 2 6 7 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                                        · exact Or.inr (fast10 113839517704225 0 1 4 6 7 11 10 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_0 G b0_3))
                                                  · exact Or.inr (fast10 151343742337825 0 1 2 3 8 6 7 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                                                · exact Or.inr (fast10 132668943695905 0 1 4 5 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 111778541535265 0 1 4 5 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 11649360819745 0 1 4 6 7 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 132668942712865 0 1 5 4 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 106280375256865 0 1 4 6 7 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_11 (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 4025542412065 0 1 10 7 6 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 132668911255585 0 1 6 4 5 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 74394580221985 0 1 10 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 74394571409185 0 1 10 11 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 74394571866145 0 1 10 11 7 6 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 95284973569825 0 1 6 7 11 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 726728541985 0 1 7 6 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
  · exact Or.inr (fast10 132668941598785 0 5 4 1 6 7 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))

theorem b910_305 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (r2_9 : G.red 2 9) (b1_4 : G.blue 1 4) (b3_5 : G.blue 3 5) (r7_11 : G.red 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e26 G with r2_10|b2_10
  · rcases e48 G with r6_8|b6_8
    · rcases e14 G with r1_6|b1_6
      · exact Or.inl (fast9 123506136221985 0 1 6 8 9 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
      · rcases e37 G with r4_7|b4_7
        · exact Or.inl (fast9 53431125745920 2 3 11 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
        · rcases e27 G with r2_11|b2_11
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 123370344088065 0 2 9 8 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
            · rcases e33 G with r3_9|b3_9
              · rcases e5 G with r0_7|b0_7
                · exact Or.inl (fast9 70813681201665 0 2 3 11 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                · rcases e34 G with r3_10|b3_10
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 115600461922560 2 9 8 6 7 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10))
                    · rcases e22 G with r2_6|b2_6
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 158563872088320 2 3 9 5 4 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) (r5_4 G) r4_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_2 G r2_11))
                        · rcases e23 G with r2_7|b2_7
                          · exact Or.inl (fast9 74112216080640 2 3 10 11 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7))
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 93013539828225 0 2 3 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 726981436705 0 1 6 7 2 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 4413773412385 0 1 8 10 4 5 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 123370335144225 0 1 9 8 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 5723739676705 0 1 9 8 10 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 63043799097600 2 3 11 5 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_2 G r2_10))
                · exact Or.inr (fast10 6005498478625 0 1 6 7 10 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 150676887070480 1 6 7 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
    · rcases e7 G with r0_9|b0_9
      · rcases e14 G with r1_6|b1_6
        · rcases e37 G with r4_7|b4_7
          · exact Or.inl (fast9 123146433038625 0 1 6 7 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e27 G with r2_11|b2_11
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 141172411468065 0 1 6 7 8 9 5 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_2 G r2_11) (r2_0 G r0_2))
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 88614889350945 0 1 6 7 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e8 G with r0_10|b0_10
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 88580538458145 0 1 6 7 11 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 96758154070305 0 1 6 7 11 5 4 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_0 G r0_2))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 88443096963105 0 1 6 7 11 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 88511817845025 0 1 6 7 11 4 5 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9) (r2_0 G r0_2))
                          · exact Or.inr (fast10 113284930185505 0 1 7 6 4 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 11034650048545 0 1 7 6 4 5 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 113286896043280 1 4 5 3 2 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
        · rcases e27 G with r2_11|b2_11
          · rcases e37 G with r4_7|b4_7
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 106172435953665 0 6 7 4 5 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 150771978236160 2 9 5 4 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_2 G r2_10))
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 57794783281665 0 2 11 10 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e9 G with r0_11|b0_11
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 70989238383105 0 2 3 11 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 74287373813025 0 1 10 11 2 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 53396652901665 0 1 11 3 2 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 158468559636225 0 9 5 4 7 6 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 186332965127440 1 4 5 3 2 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 53293034572065 0 1 11 7 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                            · exact Or.inr (fast10 185853556180240 1 4 5 3 2 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_1 G b1_11))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 70989238383105 0 2 3 11 5 4 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                        · exact Or.inr (fast10 186332966244385 0 1 4 5 3 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 70988922827265 0 2 3 11 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                      · exact Or.inr (fast10 167156004378145 0 1 4 5 3 2 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
            · rcases e24 G with r2_8|b2_8
              · rcases e4 G with r0_6|b0_6
                · rcases e2 G with r0_4|b0_4
                  · exact Or.inl (fast9 123422481999105 0 4 5 9 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 123422481868065 0 1 5 9 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 76519976232705 0 6 7 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e21 G with r2_5|b2_5
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 74150620169505 0 1 10 11 2 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_5 r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 53259899258145 0 1 11 3 2 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 70852084642305 0 2 3 11 5 4 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 186178837315600 1 7 6 8 9 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_1 G b1_11))
                          · exact Or.inr (fast10 6619427141665 0 1 7 6 8 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 8067082780705 0 1 6 7 9 8 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_5 (b5_4 G) (b4_0 G b0_4))
                · rcases e34 G with r3_10|b3_10
                  · rcases e42 G with r5_6|b5_6
                    · exact Or.inl (fast9 92979188478465 0 2 3 10 11 7 6 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_0 G r0_9))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e11 G with r1_3|b1_3
                        · exact Or.inl (fast9 111669158556705 0 1 3 2 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 109470135309345 0 1 10 2 3 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 88613768685345 0 1 5 4 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 162041943302400 2 3 10 6 7 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_2 G r2_11))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 111669158560545 0 1 2 3 10 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                                  · rcases e51 G with r6_11|b6_11
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 162042544922880 2 3 10 4 5 9 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_2 G r2_11))
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 92911156212225 0 2 3 10 11 4 5 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 7733782135585 0 1 2 3 5 4 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 150677775266320 1 2 3 5 4 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                              · rcases e19 G with r1_11|b1_11
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 59992112059425 0 1 11 2 3 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_0 G r0_9))
                                  · exact Or.inr (fast10 7179478577185 0 1 3 5 4 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                                · exact Or.inr (fast10 57610453123105 0 1 11 10 8 9 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_5 G) b5_6 (b6_0 G b0_6))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e10 G with r1_2|b1_2
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 113869582271265 0 1 2 6 7 11 10 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_0 G r0_9))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 132302178915105 0 1 2 8 9 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                              · exact Or.inr (fast10 113902587584545 0 1 6 5 4 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                          · exact Or.inr (fast10 131980223464225 0 1 2 3 5 4 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_0 G b0_6))
                        · exact Or.inr (fast10 92372037175585 0 1 8 10 11 4 5 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_0 G b0_6))
                  · rcases e17 G with r1_9|b1_9
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 123368649614625 0 1 9 8 2 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                      · rcases e49 G with r6_9|b6_9
                        · rcases e21 G with r2_5|b2_5
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 123368647264545 0 1 9 8 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e9 G with r0_11|b0_11
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 167331930400545 0 1 9 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e40 G with r4_10|b4_10
                                  · exact Or.inl (fast9 165132907153185 0 1 9 5 4 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                                  · rcases e23 G with r2_7|b2_7
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 106173607990305 0 1 5 2 3 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                                      · rcases e10 G with r1_2|b1_2
                                        · rcases e42 G with r5_6|b5_6
                                          · exact Or.inl (fast9 88581141971745 0 1 2 3 11 7 6 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_0 G r0_9))
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 158744261690145 0 1 2 4 5 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                                            · rcases e59 G with r9_11|b9_11
                                              · rcases e5 G with r0_7|b0_7
                                                · exact Or.inl (fast9 88444523004705 0 1 2 3 11 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                                · exact Or.inr (fast10 7733779916065 0 1 5 4 2 3 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 130330950587425 0 1 4 2 3 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                        · rcases e59 G with r9_11|b9_11
                                          · rcases e41 G with r4_11|b4_11
                                            · exact Or.inl (fast9 158537249981985 0 1 9 6 7 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                                            · exact Or.inr (fast10 131980223464225 0 1 2 3 5 4 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_0 G b0_6))
                                          · exact Or.inr (fast10 130330950714145 0 1 2 3 4 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 4413521754145 0 1 8 10 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 185839820111905 0 1 7 6 8 4 5 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 6619427141665 0 1 7 6 8 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 8066831122465 0 1 7 6 9 8 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 5723488018465 0 1 9 8 10 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e19 G with r1_11|b1_11
                · rcases e8 G with r0_10|b0_10
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 57793088808225 0 1 11 10 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 63084487525665 0 1 11 3 2 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_0 G r0_10))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e51 G with r6_11|b6_11
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 63180378212385 0 1 11 6 7 8 9 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_0 G r0_10))
                            · rcases e1 G with r0_3|b0_3
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 53283368835105 0 1 11 5 4 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 53258758428705 0 1 11 7 6 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 53259010086945 0 1 11 6 7 5 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_9 (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                    · rcases e18 G with r1_10|b1_10
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 109472139727905 0 1 10 2 3 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                                        · rcases e2 G with r0_4|b0_4
                                          · exact Or.inl (fast9 74148324398625 0 1 10 11 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                          · exact Or.inr (fast10 370249729825 0 1 7 6 9 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                                      · rcases e59 G with r9_11|b9_11
                                        · rcases e4 G with r0_6|b0_6
                                          · rcases e41 G with r4_11|b4_11
                                            · exact Or.inl (fast9 123422484341505 0 3 2 9 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                            · exact Or.inr (fast10 169342817297680 1 6 7 8 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                                          · exact Or.inr (fast10 3335483844385 0 1 10 4 5 3 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 169904649229840 1 6 4 5 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e41 G with r4_11|b4_11
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 53328047507745 0 1 11 4 5 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 7732070885665 0 1 6 7 5 4 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 113285181843745 0 1 6 7 4 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                · exact Or.inr (fast10 8066830999585 0 1 7 6 9 8 10 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                          · exact Or.inr (fast10 148462678197520 1 4 5 3 2 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                        · exact Or.inr (fast10 185851880695585 0 1 6 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 11034901706785 0 1 6 7 4 5 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 185852669224720 1 6 7 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_1 G b1_11))
          · exact Or.inr (fast10 113286896043280 1 4 5 3 2 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
      · rcases e27 G with r2_11|b2_11
        · rcases e24 G with r2_8|b2_8
          · rcases e34 G with r3_10|b3_10
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 88477456664865 0 1 6 7 11 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
              · rcases e41 G with r4_11|b4_11
                · rcases e23 G with r2_7|b2_7
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 109471544582400 2 3 10 6 7 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_2 G r2_9))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 88550472556800 2 3 6 7 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 162042796581120 2 3 10 4 5 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_2 G r2_11))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 165132911465505 0 1 9 2 3 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 127545653932545 0 2 3 10 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 158763473974305 0 1 3 2 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 163243123618305 0 2 3 10 4 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 149160024420385 0 1 3 5 4 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 186332966244385 0 1 4 5 3 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 9522821681185 0 1 7 6 3 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 727867151905 0 1 4 5 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e30 G with r3_6|b3_6
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 111639679484160 2 7 6 3 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_2 G r2_8))
                    · exact Or.inr (fast10 727867151905 0 1 4 5 3 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                  · exact Or.inr (fast10 132667300790305 0 1 6 3 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 9522821558305 0 1 7 6 4 5 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 726728538145 0 1 7 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 132667249219105 0 1 4 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
  · rcases e6 G with r0_8|b0_8
    · rcases e49 G with r6_9|b6_9
      · rcases e5 G with r0_7|b0_7
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 74150865557025 0 1 10 11 3 2 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
          · rcases e27 G with r2_11|b2_11
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 70851232346625 0 2 3 11 7 6 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 70813681201665 0 2 3 11 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
                · exact Or.inr (fast10 6619427145505 0 1 7 6 8 10 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 150676635412240 1 7 6 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
        · exact Or.inr (fast10 4413774652705 0 1 8 10 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 7179728995600 1 4 5 3 2 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
    · exact Or.inr (fast10 9939433388065 0 1 7 6 4 5 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_0 G b0_8))

theorem b910_306 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (r2_9 : G.red 2 9) (b1_4 : G.blue 1 4) (b3_5 : G.blue 3 5) (b7_11 : G.blue 7 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e10 G with r1_2|b1_2
    · rcases e26 G with r2_10|b2_10
      · rcases e1 G with r0_3|b0_3
        · rcases e52 G with r7_8|b7_8
          · exact Or.inl (fast9 70813429543425 0 2 3 11 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 87963235468065 0 1 2 3 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
            · rcases e33 G with r3_9|b3_9
              · rcases e48 G with r6_8|b6_8
                · exact Or.inl (fast9 88476483601185 0 1 2 3 11 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                · rcases e24 G with r2_8|b2_8
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 113526874067745 0 1 2 9 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_3 G r3_9) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 123506088567585 0 1 2 8 9 3 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 132302178915105 0 1 2 8 9 5 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                          · exact Or.inr (fast10 113264001974305 0 1 8 6 7 11 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) b3_5 (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 111068669708065 0 1 7 8 10 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 92840022074145 0 1 2 10 11 3 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                      · exact Or.inr (fast10 75892887553825 0 1 7 11 10 8 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 169352828699920 1 4 5 3 2 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
              · rcases e8 G with r0_10|b0_10
                · rcases e2 G with r0_4|b0_4
                  · rcases e22 G with r2_6|b2_6
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 88476483601185 0 1 2 3 11 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 88444271346465 0 1 2 3 11 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                        · rcases e18 G with r1_10|b1_10
                          · exact Or.inl (fast9 74148324398625 0 1 10 11 3 2 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 169696426082320 1 4 5 3 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_1 G b1_10))
                    · exact Or.inr (fast10 150678025684240 1 4 5 3 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                  · exact Or.inr (fast10 76373923889185 0 1 7 11 10 8 9 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) b3_5 (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 169769324204065 0 1 4 5 3 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_7 G b7_8) b7_11 (b11_10 G) (b10_0 G b0_10))
        · exact Or.inr (fast10 92373599690785 0 1 8 10 11 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
      · rcases e53 G with r7_9|b7_9
        · exact Or.inl (fast9 88444271346465 0 1 2 3 11 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
        · exact Or.inr (fast10 130405947819280 1 4 5 3 2 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_1 G b1_8))
    · exact Or.inr (fast10 150678026924560 1 2 3 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
  · rcases e26 G with r2_10|b2_10
    · rcases e32 G with r3_8|b3_8
      · rcases e22 G with r2_6|b2_6
        · rcases e1 G with r0_3|b0_3
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 92874379137825 0 1 2 10 11 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
            · exact Or.inr (fast10 150678026924560 1 2 3 5 4 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
          · exact Or.inr (fast10 92373599690785 0 1 8 10 11 7 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
        · exact Or.inr (fast10 150678025684240 1 4 5 3 2 6 7 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
      · exact Or.inr (fast10 148462427656225 0 1 4 5 3 8 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))
    · exact Or.inr (fast10 148436657853985 0 1 4 5 3 2 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_0 G b0_6))

theorem b910_307 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (b2_9 : G.blue 2 9) (r3_4 : G.red 3 4) (r5_10 : G.red 5 10) (r0_11 : G.red 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e14 G with r1_6|b1_6
  · rcases e48 G with r6_8|b6_8
    · exact Or.inl (fast9 360834369825 0 1 6 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
    · rcases e53 G with r7_9|b7_9
      · exact Or.inl (fast9 344728242465 0 1 6 7 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
      · rcases e54 G with r7_10|b7_10
        · exact Or.inl (fast9 5498688997665 0 1 6 7 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
        · rcases e1 G with r0_3|b0_3
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 434923671585 0 1 6 7 8 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 148435200479265 0 1 6 7 4 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
              · rcases e27 G with r2_11|b2_11
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 158330804140065 0 1 6 7 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
                  · rcases e19 G with r1_11|b1_11
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 158604608305185 0 1 6 9 5 4 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_11 (r11_0 G r0_11))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 53210357732385 0 1 11 2 8 9 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                          · rcases e31 G with r3_7|b3_7
                            · exact Or.inl (fast9 123146435384865 0 1 6 7 3 2 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                            · rcases e51 G with r6_11|b6_11
                              · exact Or.inl (fast9 75866359433505 0 1 6 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 132668155306240 2 3 7 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 148434126719265 0 1 6 3 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · exact Or.inr (fast10 290037851425 0 1 8 9 2 3 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e31 G with r3_7|b3_7
                        · exact Or.inl (fast9 123764910085665 0 1 6 7 3 2 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 113868181554465 0 1 4 3 2 11 10 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_0 G r0_9))
                          · exact Or.inr (fast10 186333938210320 1 4 5 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 57901937262625 0 1 11 10 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_7 G b7_10) (b7_5 G b5_7) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e29 G with r3_5|b3_5
                  · rcases e2 G with r0_4|b0_4
                    · rcases e8 G with r0_10|b0_10
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 9896737596705 0 1 6 7 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 150920861479425 0 2 8 9 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 97857667817505 0 1 6 7 11 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                            · rcases e3 G with r0_5|b0_5
                              · rcases e31 G with r3_7|b3_7
                                · exact Or.inl (fast9 167126899249185 0 1 6 7 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e13 G with r1_5|b1_5
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 150634222743585 0 1 6 7 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_0 G r0_10))
                                    · rcases e30 G with r3_6|b3_6
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 150908026908705 0 1 6 9 5 4 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_0 G r0_10))
                                        · exact Or.inr (fast10 186333771669760 2 3 7 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                                      · exact Or.inr (fast10 186334527627520 2 3 6 4 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                                  · exact Or.inr (fast10 150677454284560 1 5 4 6 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                              · exact Or.inr (fast10 94572909233185 0 1 8 2 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e30 G with r3_6|b3_6
                          · rcases e55 G with r7_11|b7_11
                            · exact Or.inl (fast9 87962063300385 0 1 6 7 11 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) (r4_0 G r0_4))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 167125825504545 0 1 6 3 2 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 169614818805025 0 1 8 9 2 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_4 b4_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169622049421345 0 1 7 9 8 6 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 11584405833505 0 1 7 6 4 5 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 113539759605025 0 1 8 9 2 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                  · exact Or.inr (fast10 150676635412240 1 7 6 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 75866359433505 0 1 6 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 95138693032225 0 1 7 6 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
  · rcases e41 G with r4_11|b4_11
    · rcases e6 G with r0_8|b0_8
      · exact Or.inl (fast9 95146418123265 0 2 3 4 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
      · rcases e31 G with r3_7|b3_7
        · rcases e48 G with r6_8|b6_8
          · exact Or.inl (fast9 158837646569985 0 2 3 7 6 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 158764547715585 0 2 3 7 8 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 158743156765185 0 2 3 7 6 9 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_0 G r0_11))
              · rcases e19 G with r1_11|b1_11
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 58276100213025 0 1 11 5 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_10 (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e55 G with r7_11|b7_11
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 105761158301985 0 1 9 5 4 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 52778576931105 0 1 11 4 5 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 57176908787745 0 1 11 10 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) r3_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 53291960846625 0 1 11 3 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 52778543384865 0 1 11 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e33 G with r3_9|b3_9
                                    · exact Or.inl (fast9 57655647635745 0 1 11 10 4 5 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_9 (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e13 G with r1_5|b1_5
                                      · exact Or.inl (fast9 111052556896545 0 1 5 4 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                      · rcases e20 G with r2_4|b2_4
                                        · rcases e38 G with r4_8|b4_8
                                          · exact Or.inl (fast9 53210357467425 0 1 11 4 8 9 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e54 G with r7_10|b7_10
                                            · exact Or.inl (fast9 59375512488225 0 1 11 4 5 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e27 G with r2_11|b2_11
                                              · rcases e5 G with r0_7|b0_7
                                                · exact Or.inl (fast9 57177026234145 0 1 11 10 5 4 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 (r7_0 G r0_7))
                                                · exact Or.inr (fast10 591182198305 0 1 5 4 6 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                                              · exact Or.inr (fast10 148478717331745 0 1 5 4 6 7 10 11 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_0 G b0_8))
                                        · exact Or.inr (fast10 526539580705 0 1 5 4 2 3 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_0 G b0_8))
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 53137342171425 0 1 11 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                · rcases e42 G with r5_6|b5_6
                                  · exact Or.inl (fast9 52778543384865 0 1 11 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e1 G with r0_3|b0_3
                                    · rcases e11 G with r1_3|b1_3
                                      · rcases e32 G with r3_8|b3_8
                                        · exact Or.inl (fast9 53218945304865 0 1 11 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 53190759581985 0 1 11 4 5 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 113547033444385 0 1 7 9 8 11 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_0 G b0_6))
                                      · exact Or.inr (fast10 167168807744545 0 1 3 2 6 5 4 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 111630545627425 0 1 6 4 10 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 662304028705 0 1 7 6 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 53291960846625 0 1 11 3 4 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                        · rcases e29 G with r3_5|b3_5
                          · rcases e30 G with r3_6|b3_6
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 53190759581985 0 1 11 4 5 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · rcases e13 G with r1_5|b1_5
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 167127750561825 0 1 5 4 3 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 92360859355425 0 1 5 10 11 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e34 G with r3_10|b3_10
                                      · rcases e38 G with r4_8|b4_8
                                        · exact Or.inl (fast9 167422123733025 0 1 5 9 8 4 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) r3_10 (r10_11 G) (r11_0 G r0_11))
                                        · rcases e3 G with r0_5|b0_5
                                          · rcases e23 G with r2_7|b2_7
                                            · exact Or.inl (fast9 87963198581025 0 1 5 4 11 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                                            · rcases e22 G with r2_6|b2_6
                                              · exact Or.inl (fast9 87962946922785 0 1 5 4 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                              · rcases e32 G with r3_8|b3_8
                                                · exact Or.inl (fast9 53218945304865 0 1 11 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                                · rcases e42 G with r5_6|b5_6
                                                  · exact Or.inl (fast9 52778543384865 0 1 11 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                                  · rcases e58 G with r9_10|b9_10
                                                    · exact Or.inl (fast9 111325555951905 0 1 5 9 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                                                    · exact Or.inr (fast10 132604485763105 0 1 6 5 4 7 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_7 b7_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 130040933711905 0 1 6 9 8 10 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 95220549056545 0 1 6 7 11 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 130406031818785 0 1 5 4 6 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 76528633280545 0 1 7 11 10 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 662304028705 0 1 7 6 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 95138944690465 0 1 6 7 11 10 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                · rcases e29 G with r3_5|b3_5
                  · rcases e40 G with r4_10|b4_10
                    · rcases e17 G with r1_9|b1_9
                      · exact Or.inl (fast9 129948535064865 0 1 9 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 164927910654465 0 2 3 7 6 10 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) r5_11 (r11_0 G r0_11))
                        · rcases e21 G with r2_5|b2_5
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 111052976321025 0 2 5 4 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e1 G with r0_3|b0_3
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 167486551437825 0 2 3 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 167470445310465 0 2 3 7 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                  · exact Or.inr (fast10 57700285192225 0 1 11 10 6 7 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 57756119771425 0 1 11 10 6 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 57836121229345 0 1 11 10 6 4 5 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e11 G with r1_3|b1_3
                        · rcases e30 G with r3_6|b3_6
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 158331091564065 0 1 3 6 7 2 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_2 G r2_7) r2_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 57838009649185 0 1 11 10 4 6 7 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_2 G b2_7) b2_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 57836130629665 0 1 11 10 4 6 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 186115546424080 1 3 2 9 8 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_1 G b1_11))
                      · exact Or.inr (fast10 186179089073680 1 6 7 8 9 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_1 G b1_11))
                  · exact Or.inr (fast10 662304028705 0 1 7 6 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
        · rcases e13 G with r1_5|b1_5
          · rcases e59 G with r9_11|b9_11
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 158909498414625 0 1 5 4 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 94832881535265 0 1 5 9 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                · rcases e51 G with r6_11|b6_11
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 105554277533985 0 1 5 7 6 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 663091443745 0 1 6 4 5 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 105913897158945 0 1 5 8 9 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 95284730732800 2 3 7 6 11 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9))
            · exact Or.inr (fast10 151158203110945 0 1 6 7 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
          · exact Or.inr (fast10 663122901025 0 1 5 4 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
    · rcases e11 G with r1_3|b1_3
      · rcases e24 G with r2_8|b2_8
        · exact Or.inl (fast9 167559566472225 0 1 3 2 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
        · rcases e31 G with r3_7|b3_7
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 158837646569505 0 1 3 7 6 8 9 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_0 G r0_11))
            · rcases e8 G with r0_10|b0_10
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 167539249262625 0 1 3 7 6 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 167560640213025 0 1 3 7 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 111639092278305 0 1 3 2 10 11 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 167127469274145 0 1 3 2 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e13 G with r1_5|b1_5
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 163829220652065 0 1 3 2 10 6 7 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) r5_11 (r11_0 G r0_11))
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 163829252109345 0 1 3 2 10 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                                · rcases e29 G with r3_5|b3_5
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 164342634918945 0 1 3 2 10 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                    · rcases e20 G with r2_4|b2_4
                                      · exact Or.inl (fast9 167126846813985 0 1 3 7 5 4 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_10 (r10_11 G) (r11_0 G r0_11))
                                      · exact Or.inr (fast10 111712972245025 0 1 7 6 10 11 4 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) b2_9 (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 150676099781665 0 1 6 2 3 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                            · exact Or.inr (fast10 76375946102800 1 5 4 11 10 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_6 (b6_7 G) (b7_1 G b1_7))
                        · rcases e7 G with r0_9|b0_9
                          · rcases e18 G with r1_10|b1_10
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 6150399931425 0 1 3 2 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 130362013397025 0 1 3 7 6 10 11 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_0 G r0_9))
                                · exact Or.inr (fast10 113912066670625 0 1 7 5 4 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 74330723909665 0 1 10 11 4 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 132668374515745 0 1 6 7 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · rcases e3 G with r0_5|b0_5
                      · rcases e42 G with r5_6|b5_6
                        · rcases e2 G with r0_4|b0_4
                          · rcases e13 G with r1_5|b1_5
                            · rcases e50 G with r6_10|b6_10
                              · exact Or.inl (fast9 129743538696225 0 1 3 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 167127752650785 0 1 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 150849540091905 0 8 9 5 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 113911995369505 0 1 7 6 4 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 76448960546320 1 5 4 11 10 2 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                          · exact Or.inr (fast10 167560683849505 0 1 6 7 8 9 2 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                        · exact Or.inr (fast10 113911714351120 1 7 6 5 4 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_1 G b1_8))
                      · exact Or.inr (fast10 148456679736865 0 1 6 7 8 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) b2_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
              · rcases e23 G with r2_7|b2_7
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 167126647591425 0 2 7 6 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_7 (r7_6 G) (r6_3 G r3_6) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 169612671477025 0 1 8 9 2 3 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169614282065185 0 1 8 9 2 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e18 G with r1_10|b1_10
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 74255697334305 0 1 10 11 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e42 G with r5_6|b5_6
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 167127752650785 0 1 3 4 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e59 G with r9_11|b9_11
                    · exact Or.inl (fast9 74010883229985 0 1 10 11 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 151158203110945 0 1 6 7 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                · exact Or.inr (fast10 132668122865920 2 3 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
            · exact Or.inr (fast10 169541267641360 1 8 9 2 3 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_1 G b1_10))
      · exact Or.inr (fast10 130041560703760 1 3 2 9 8 10 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_1 G b1_7))

theorem b910_308 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (b2_9 : G.blue 2 9) (_r3_4 : G.red 3 4) (r5_10 : G.red 5 10) (b0_11 : G.blue 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e30 G with r3_6|b3_6
  · rcases e20 G with r2_4|b2_4
    · rcases e5 G with r0_7|b0_7
      · exact Or.inl (fast9 111053228962305 0 2 4 5 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 94558058203425 0 1 6 3 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
        · rcases e11 G with r1_3|b1_3
          · rcases e31 G with r3_7|b3_7
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 434873317665 0 1 3 7 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
              · rcases e21 G with r2_5|b2_5
                · rcases e48 G with r6_8|b6_8
                  · exact Or.inl (fast9 433866684705 0 1 3 6 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 6598486931745 0 1 3 6 7 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                    · rcases e51 G with r6_11|b6_11
                      · exact Or.inl (fast9 94558074976545 0 1 3 6 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e34 G with r3_10|b3_10
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 413734025505 0 1 3 6 7 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                            · rcases e13 G with r1_5|b1_5
                              · rcases e1 G with r0_3|b0_3
                                · rcases e55 G with r7_11|b7_11
                                  · exact Or.inl (fast9 105554533431585 0 1 3 6 7 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 111050749393185 0 1 3 6 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                    · rcases e44 G with r5_8|b5_8
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 369442175265 0 1 3 6 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                        · rcases e32 G with r3_8|b3_8
                                          · rcases e58 G with r9_10|b9_10
                                            · exact Or.inl (fast9 6957854898465 0 1 3 8 9 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_10 (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                            · rcases e43 G with r5_7|b5_7
                                              · rcases e59 G with r9_11|b9_11
                                                · exact Or.inl (fast9 105913901398305 0 1 3 8 9 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                                · rcases e17 G with r1_9|b1_9
                                                  · exact Or.inl (fast9 225326422305 0 1 9 8 3 6 7 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_2 G r2_5) (r2_0 G r0_2))
                                                  · rcases e3 G with r0_5|b0_5
                                                    · rcases e18 G with r1_10|b1_10
                                                      · exact Or.inl (fast9 3300237265185 0 1 10 3 6 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                                      · rcases e19 G with r1_11|b1_11
                                                        · exact Or.inl (fast9 52778260515105 0 1 11 3 6 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                                        · rcases e57 G with r8_11|b8_11
                                                          · exact Or.inl (fast9 94575187736865 0 1 3 8 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                                                          · rcases e42 G with r5_6|b5_6
                                                            · rcases e26 G with r2_10|b2_10
                                                              · exact Or.inl (fast9 131942810925345 0 1 3 6 7 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                                              · rcases e33 G with r3_9|b3_9
                                                                · rcases e27 G with r2_11|b2_11
                                                                  · exact Or.inl (fast9 148435485341985 0 1 3 6 7 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                                                  · rcases e2 G with r0_4|b0_4
                                                                    · rcases e38 G with r4_8|b4_8
                                                                      · exact Or.inl (fast9 516812255265 0 1 3 6 7 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                                                      · exact Or.inr (fast10 186325143980065 0 1 7 6 4 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_0 G b0_11))
                                                                    · exact Or.inr (fast10 130032434021665 0 1 8 9 2 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                                                · exact Or.inr (fast10 186252380895265 0 1 6 7 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                                                            · rcases e39 G with r4_9|b4_9
                                                              · rcases e40 G with r4_10|b4_10
                                                                · exact Or.inl (fast9 148794856845345 0 1 3 8 9 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_4 G r4_9) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                                                · exact Or.inr (fast10 130397946314785 0 1 6 5 4 10 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_0 G b0_7))
                                                              · exact Or.inr (fast10 186262049062945 0 1 6 5 4 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_9 (b9_8 G) (b8_7 G b7_8) b7_10 (b10_11 G) (b11_0 G b0_11))
                                                    · exact Or.inr (fast10 130104099930145 0 1 7 8 9 10 11 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                              · exact Or.inr (fast10 186398952128545 0 1 6 4 5 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 186196546319905 0 1 6 7 9 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_2 G b2_9) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186326474555425 0 1 6 4 5 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 76447783889185 0 1 6 11 10 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_7 G b7_10) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 186334559076385 0 1 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 186252380899105 0 1 6 7 8 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 591150737185 0 1 6 4 5 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_0 G b0_7))
                · exact Or.inr (fast10 186332917007905 0 1 6 4 5 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186333985265185 0 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186333448394305 0 7 6 1 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_1 G b1_6) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
    · exact Or.inr (fast10 186333733914145 0 1 7 6 4 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 186333733606945 0 1 7 6 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_309 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (_r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (b2_9 : G.blue 2 9) (r3_4 : G.red 3 4) (b5_10 : G.blue 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e5 G with r0_7|b0_7
  · rcases e11 G with r1_3|b1_3
    · rcases e48 G with r6_8|b6_8
      · exact Or.inl (fast9 444937285665 0 1 3 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
      · rcases e27 G with r2_11|b2_11
        · rcases e34 G with r3_10|b3_10
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 88478748521505 0 1 3 2 11 5 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 88444523000865 0 1 3 2 11 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 57763022918145 0 2 11 10 3 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e59 G with r9_11|b9_11
                  · rcases e55 G with r7_11|b7_11
                    · rcases e42 G with r5_6|b5_6
                      · exact Or.inl (fast9 88375804572705 0 1 3 2 11 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_9 G r9_11) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_0 G r0_7))
                      · rcases e20 G with r2_4|b2_4
                        · exact Or.inl (fast9 141220947244065 0 1 3 2 4 5 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_9 r9_11 (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 53053991841825 0 1 11 9 5 4 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) (r4_3 G r3_4) r3_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 186333452895760 1 7 6 5 4 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
                          · exact Or.inr (fast10 9939435607585 0 1 7 6 3 2 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (fast10 76528673554465 0 1 7 11 10 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 149096373747745 0 1 7 6 4 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 7259087468560 1 7 6 4 5 10 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
        · exact Or.inr (fast10 130404389750800 1 7 6 4 5 10 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) b2_9 (b9_8 G) (b8_1 G b1_8))
    · exact Or.inr (fast10 6896265732880 1 3 2 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
  · rcases e26 G with r2_10|b2_10
    · rcases e11 G with r1_3|b1_3
      · rcases e59 G with r9_11|b9_11
        · exact Or.inl (fast9 132353717713185 0 1 3 4 5 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
        · exact Or.inr (fast10 94848606011425 0 1 8 9 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
      · exact Or.inr (fast10 6896265732880 1 3 2 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
    · exact Or.inr (fast10 6887675790625 0 1 8 9 2 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_310 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (r3_11 : G.red 3 11) (r5_11 : G.red 5 11) (b1_8 : G.blue 1 8) (b2_9 : G.blue 2 9) (b3_4 : G.blue 3 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · rcases e5 G with r0_7|b0_7
    · rcases e19 G with r1_11|b1_11
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 70813681201665 0 2 3 11 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_0 G r0_7))
        · rcases e46 G with r5_10|b5_10
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 57616991553825 0 1 11 10 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 63178977330465 0 1 11 3 2 8 9 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_0 G r0_10))
              · rcases e51 G with r6_11|b6_11
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 63180386598945 0 1 11 6 7 8 9 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_0 G r0_10))
                  · rcases e29 G with r3_5|b3_5
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 52777975187745 0 1 11 6 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 76349895094785 0 2 3 11 10 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e13 G with r1_5|b1_5
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 87963483793185 0 1 5 4 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                              · rcases e3 G with r0_5|b0_5
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 123421626239265 0 1 5 9 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_7 G r7_9) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 113252252004945 0 2 3 5 1 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_1 G r1_5) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                    · rcases e9 G with r0_11|b0_11
                                      · rcases e43 G with r5_7|b5_7
                                        · rcases e2 G with r0_4|b0_4
                                          · rcases e30 G with r3_6|b3_6
                                            · exact Or.inl (fast9 52778291726625 0 1 11 4 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                            · rcases e14 G with r1_6|b1_6
                                              · exact Or.inl (fast9 123146432055585 0 1 6 7 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                              · rcases e26 G with r2_10|b2_10
                                                · exact Or.inl (fast9 129744925377825 0 1 5 3 2 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                                · rcases e44 G with r5_8|b5_8
                                                  · rcases e7 G with r0_9|b0_9
                                                    · exact Or.inl (fast9 71023281058305 0 2 3 11 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                                                    · exact Or.inr (fast10 9523066922785 0 1 6 7 4 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                                  · rcases e18 G with r1_10|b1_10
                                                    · exact Or.inl (fast9 126445284264225 0 1 10 5 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                                    · exact Or.inr (fast10 11292314667280 1 6 7 9 8 5 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_1 G b1_10))
                                          · exact Or.inr (fast10 6005237389345 0 1 7 6 10 8 9 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_0 G b0_4))
                                        · rcases e57 G with r8_11|b8_11
                                          · exact Or.inl (fast9 123517223842305 0 2 3 5 9 8 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                                          · exact Or.inr (fast10 149161366462720 2 3 4 5 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
                                      · exact Or.inr (fast10 186333666760225 0 1 7 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 443265156385 0 1 7 6 2 9 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) (b5_0 G b0_5))
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 80264942680065 0 7 6 11 4 5 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_0 G r0_10))
                              · exact Or.inr (fast10 7179728012560 1 5 4 3 2 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                          · rcases e10 G with r1_2|b1_2
                            · exact Or.inl (fast9 129744927474465 0 1 2 3 5 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 95140656198160 1 2 3 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e18 G with r1_10|b1_10
                        · rcases e7 G with r0_9|b0_9
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 74287457697825 0 1 10 11 6 7 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_0 G r0_9))
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 74285763221025 0 1 10 11 3 2 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 74150018875425 0 1 10 11 6 7 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e41 G with r4_11|b4_11
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 74150872154145 0 1 10 11 4 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                      · rcases e3 G with r0_5|b0_5
                                        · rcases e6 G with r0_8|b0_8
                                          · rcases e27 G with r2_11|b2_11
                                            · rcases e33 G with r3_9|b3_9
                                              · exact Or.inl (fast9 109470130997025 0 1 10 5 4 11 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_0 G r0_9))
                                              · rcases e30 G with r3_6|b3_6
                                                · exact Or.inl (fast9 108854205837345 0 1 10 5 4 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_3 G r3_11) r3_6 (r6_7 G) (r7_0 G r0_7))
                                                · rcases e31 G with r3_7|b3_7
                                                  · exact Or.inl (fast9 108854071625505 0 1 10 5 4 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                                                  · rcases e22 G with r2_6|b2_6
                                                    · exact Or.inl (fast9 108854205810465 0 1 10 5 4 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_2 G r2_11) r2_6 (r6_7 G) (r7_0 G r0_7))
                                                    · rcases e1 G with r0_3|b0_3
                                                      · rcases e23 G with r2_7|b2_7
                                                        · exact Or.inl (fast9 108854071621665 0 1 10 5 4 11 3 2 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_0 G r0_7))
                                                        · rcases e26 G with r2_10|b2_10
                                                          · exact Or.inl (fast9 109470135309345 0 1 10 2 3 11 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_0 G r0_9))
                                                          · rcases e57 G with r8_11|b8_11
                                                            · exact Or.inl (fast9 126813208614945 0 1 10 5 9 8 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                                            · exact Or.inr (fast10 167169309828880 1 7 6 4 5 3 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_1 G b1_8))
                                                      · exact Or.inr (fast10 434674116385 0 1 7 6 8 9 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                                            · exact Or.inr (fast10 150676635412240 1 7 6 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))
                                          · exact Or.inr (fast10 662304028705 0 1 7 6 4 5 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 434675222305 0 1 7 6 8 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 95277813080320 2 3 5 4 11 10 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_2 G b2_9))
                                · exact Or.inr (fast10 186333666760225 0 1 7 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 726728538145 0 1 7 6 4 5 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 11584119531280 1 7 6 4 5 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_1 G b1_10))
                      · exact Or.inr (fast10 434674239265 0 1 7 6 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) (b4_0 G b0_4))
                · rcases e40 G with r4_10|b4_10
                  · rcases e43 G with r5_7|b5_7
                    · rcases e7 G with r0_9|b0_9
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 53397021541665 0 1 11 3 2 6 7 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_0 G r0_9))
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 62673865162785 0 1 11 3 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 57795099820065 0 1 11 10 4 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_0 G r0_9))
                              · rcases e12 G with r1_4|b1_4
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 93013697298465 0 1 4 10 11 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 92361401263905 0 1 4 10 11 3 2 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_7 (r7_0 G r0_7))
                                    · rcases e34 G with r3_10|b3_10
                                      · exact Or.inl (fast9 92361401512545 0 2 3 10 11 1 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11) r1_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                                      · exact Or.inr (fast10 111778791112960 2 5 4 3 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_5 (b5_4 G) (b4_3 G b3_4) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                                · exact Or.inr (fast10 148806272431120 1 4 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                            · exact Or.inr (fast10 443265156385 0 1 7 6 2 9 8 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_3 G b3_8) b3_4 (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 95276131977505 0 1 7 6 11 10 8 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_9 (b9_0 G b0_9))
                    · exact Or.inr (fast10 132668692046080 2 3 4 5 7 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                  · exact Or.inr (fast10 76528314906640 1 7 6 11 10 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
          · rcases e50 G with r6_10|b6_10
            · rcases e3 G with r0_5|b0_5
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 63043547430945 0 1 11 5 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_10 (r10_0 G r0_10))
                · rcases e59 G with r9_11|b9_11
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 113613025063425 0 2 3 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 113595849572865 0 2 4 5 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 62949059592225 0 1 11 9 5 4 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_5 G r5_9) (r5_4 G) r4_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                          · rcases e11 G with r1_3|b1_3
                            · rcases e24 G with r2_8|b2_8
                              · exact Or.inl (fast9 151066892055585 0 1 3 2 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 113595849572385 0 1 4 5 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                                · rcases e27 G with r2_11|b2_11
                                  · rcases e51 G with r6_11|b6_11
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 95657622254625 0 1 3 2 11 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                                      · rcases e57 G with r8_11|b8_11
                                        · rcases e34 G with r3_10|b3_10
                                          · rcases e53 G with r7_9|b7_9
                                            · exact Or.inl (fast9 88512675197985 0 1 3 2 11 6 7 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 88444523000865 0 1 3 2 11 5 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_0 G r0_7))
                                              · rcases e43 G with r5_7|b5_7
                                                · exact Or.inl (fast9 97858554442785 0 1 3 2 11 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) r5_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                                                · rcases e1 G with r0_3|b0_3
                                                  · rcases e2 G with r0_4|b0_4
                                                    · exact Or.inl (fast9 88467745354785 0 1 3 2 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                                                    · exact Or.inr (fast10 427476796705 0 1 8 3 2 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 581267859745 0 1 4 5 7 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                                          · exact Or.inr (fast10 4916281234960 1 4 5 10 3 2 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 130292221228065 0 1 3 2 6 10 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_0 G r0_5))
                                          · exact Or.inr (fast10 92387585194000 1 4 5 10 11 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_1 G b1_7))
                                    · exact Or.inr (fast10 148806272431120 1 4 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                                  · exact Or.inr (fast10 92396175128080 1 4 5 10 11 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                            · exact Or.inr (fast10 6896265732880 1 3 2 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                        · exact Or.inr (fast10 185852697605665 0 1 7 6 4 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e2 G with r0_4|b0_4
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 151066892055585 0 1 3 2 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 75868291018785 0 1 3 11 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 167844474200320 2 3 4 5 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                      · exact Or.inr (fast10 132376069537825 0 1 7 6 8 9 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 6896265732880 1 3 2 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
              · exact Or.inr (fast10 434675222305 0 1 7 6 8 9 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 5060064344080 1 7 6 10 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
      · exact Or.inr (fast10 186333448656400 1 7 6 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
    · rcases e30 G with r3_6|b3_6
      · rcases e19 G with r1_11|b1_11
        · rcases e42 G with r5_6|b5_6
          · rcases e46 G with r5_10|b5_10
            · rcases e27 G with r2_11|b2_11
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 62673866145825 0 1 11 3 6 7 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_10 (r10_0 G r0_10))
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 10403828478465 0 2 3 6 7 8 9 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_0 G r0_10))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 74255797604385 0 1 10 11 3 6 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_5 G r5_6) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 73667403155745 0 1 10 11 4 5 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 126445001148705 0 1 10 7 6 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_6 G) (r6_5 G r5_6) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 93021207427105 0 1 7 10 11 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 3662148040225 0 1 10 8 9 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 92374697539105 0 1 8 10 11 2 3 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e55 G with r7_11|b7_11
              · rcases e59 G with r9_11|b9_11
                · rcases e12 G with r1_4|b1_4
                  · exact Or.inl (fast9 123147001235745 0 1 4 5 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 53293118130465 0 1 11 7 6 5 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 123353159469345 0 1 9 5 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_5 G r5_9) r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 53137459153185 0 1 11 8 9 5 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) r5_6 (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 94784181501985 0 1 9 8 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 9241310217505 0 1 4 3 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 94848606011425 0 1 8 9 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 57836572145680 1 7 11 10 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
          · exact Or.inr (fast10 290607031585 0 1 8 9 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 186333448656400 1 7 6 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))
      · rcases e12 G with r1_4|b1_4
        · rcases e57 G with r8_11|b8_11
          · exact Or.inl (fast9 123514673924385 0 1 4 5 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 130085973887265 0 1 4 5 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 76294339462945 0 1 8 11 10 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
        · rcases e46 G with r5_10|b5_10
          · rcases e19 G with r1_11|b1_11
            · rcases e40 G with r4_10|b4_10
              · rcases e43 G with r5_7|b5_7
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 80266051203585 0 2 3 11 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
                  · exact Or.inr (fast10 148806272431120 1 4 3 2 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7))
                · exact Or.inr (fast10 290574591265 0 1 8 9 2 3 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_0 G b0_7))
              · exact Or.inr (fast10 4834673788705 0 1 4 10 8 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 57611231725345 0 1 11 10 8 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
          · exact Or.inr (fast10 4834676868880 1 4 5 10 8 9 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7))
  · exact Or.inr (fast10 11584399566625 0 1 7 6 4 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
end WildCycles.Offset
