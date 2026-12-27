import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_581 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (r5_11 : G.red 5 11) (b1_2 : G.blue 1 2) (b1_10 : G.blue 1 10) (b2_8 : G.blue 2 8) (r0_5 : G.red 0 5) (r1_8 : G.red 1 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · exact Or.inl (fast9 141027139675425 0 1 8 9 2 3 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
  · rcases e49 G with r6_9|b6_9
    · exact Or.inl (fast9 141026955128865 0 1 8 9 6 7 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_5 G r5_11) (r5_0 G r0_5))
    · rcases e28 G with r3_4|b3_4
      · rcases e53 G with r7_9|b7_9
        · exact Or.inl (fast9 289215578145 0 1 8 9 7 6 4 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_3 G r3_4) r3_5 (r5_0 G r0_5))
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 88250313633825 0 1 8 9 11 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_0 G r0_5))
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 87975553155105 0 1 8 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · rcases e4 G with r0_6|b0_6
              · rcases e40 G with r4_10|b4_10
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 148721842409505 0 1 8 9 3 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_4 r4_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 123435363950625 0 1 8 9 4 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_3 G r3_4) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 129744674045985 0 1 5 3 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 113627658230305 0 1 5 4 9 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 130316438094625 0 1 2 3 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                · rcases e15 G with r1_7|b1_7
                  · rcases e51 G with r6_11|b6_11
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 141025409912865 0 1 8 9 3 4 5 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_0 G r0_6))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 123160490237985 0 1 8 5 4 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 76106828257825 0 1 9 11 10 4 5 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 113491373496865 0 1 9 7 6 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 113628527237665 0 1 7 6 9 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 130316186436385 0 1 2 3 8 10 11 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
      · rcases e43 G with r5_7|b5_7
        · rcases e9 G with r0_11|b0_11
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast9 158619591340065 0 1 8 9 4 5 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_7 r7_11 (r11_0 G r0_11))
            · rcases e54 G with r7_10|b7_10
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 167415415590945 0 1 8 9 3 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_5 r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 158618888896545 0 1 8 9 7 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                  · rcases e4 G with r0_6|b0_6
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 88248851914785 0 1 8 9 11 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 113264885256225 0 1 8 5 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 76098238454305 0 1 9 11 10 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 70383367114785 0 1 8 11 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 r8_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · exact Or.inr (fast10 74241093432865 0 1 10 11 8 2 3 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8) (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
              · rcases e42 G with r5_6|b5_6
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 158619707768865 0 1 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 3712017275425 0 1 10 7 6 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 4605655685665 0 1 9 10 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · rcases e42 G with r5_6|b5_6
            · rcases e45 G with r5_9|b5_9
              · rcases e46 G with r5_10|b5_10
                · rcases e37 G with r4_7|b4_7
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150922740129825 0 1 8 9 5 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 289500844065 0 1 8 9 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                      · rcases e15 G with r1_7|b1_7
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 88250582065185 0 1 8 9 11 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_3 G r3_11) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                          · rcases e52 G with r7_8|b7_8
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 148434948821025 0 1 7 6 4 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 131942277211425 0 1 7 6 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                · rcases e5 G with r0_7|b0_7
                                  · exact Or.inl (fast9 130032556081185 0 1 8 9 5 10 11 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) r5_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_0 G r0_7))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 129743254290465 0 1 7 6 4 10 11 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_0 G r0_5))
                                    · exact Or.inr (fast10 7179726045985 0 1 2 3 4 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 186197401944865 0 1 2 3 9 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186196294657825 0 1 7 6 9 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186368949306145 0 1 2 3 4 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186040812266785 0 1 9 8 2 3 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186332867805985 0 1 2 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186367344984865 0 1 2 3 4 5 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_6 b6_9 b9_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 3575115192865 0 1 10 9 6 7 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))

theorem b910_582 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (r5_11 : G.red 5 11) (b1_2 : G.blue 1 2) (_b1_10 : G.blue 1 10) (b2_8 : G.blue 2 8) (r0_5 : G.red 0 5) (_b1_8 : G.blue 1 8) (r2_4 : G.red 2 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · exact Or.inl (fast9 150635075154945 0 5 3 2 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
  · rcases e51 G with r6_11|b6_11
    · rcases e15 G with r1_7|b1_7
      · exact Or.inl (fast9 140738370565665 0 1 7 6 4 2 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_0 G r0_5))
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 87962064283425 0 1 6 7 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
        · rcases e19 G with r1_11|b1_11
          · exact Or.inl (fast9 52777977407265 0 1 11 6 7 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
          · rcases e45 G with r5_9|b5_9
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 53147943379200 2 3 11 5 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
              · rcases e46 G with r5_10|b5_10
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 111258850894080 2 3 9 5 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_5 G r5_9) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                  · exact Or.inr (fast10 169622871487105 0 2 3 9 8 7 6 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_1 G b1_6) b1_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e28 G with r3_4|b3_4
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 105842898182400 2 3 8 9 5 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e49 G with r6_9|b6_9
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 70885586837760 2 3 5 11 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                          · rcases e34 G with r3_10|b3_10
                            · exact Or.inl (fast9 74081866686720 2 3 10 11 5 9 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_6 G r6_9) (r6_7 G) (r7_4 G r4_7) (r4_2 G r2_4))
                            · exact Or.inr (fast10 8818699704865 0 1 6 7 8 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 57554541517345 0 1 11 10 9 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 7732071864865 0 1 6 7 4 5 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 11017725179425 0 1 6 7 8 2 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_0 G b0_10))
            · rcases e28 G with r3_4|b3_4
              · rcases e40 G with r4_10|b4_10
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 140739477845025 0 1 3 2 4 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 129744672994305 0 5 3 2 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e53 G with r7_9|b7_9
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 123434516947200 2 3 8 9 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                        · exact Or.inr (fast10 130105733034625 0 2 3 8 9 10 11 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_1 G b1_11) b1_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 95140404277825 0 2 3 1 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                · rcases e30 G with r3_6|b3_6
                  · rcases e32 G with r3_8|b3_8
                    · rcases e23 G with r2_7|b2_7
                      · rcases e34 G with r3_10|b3_10
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 73668983531265 0 3 10 11 6 7 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) r2_4 (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 57690007382305 0 1 11 10 4 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 141027758711040 2 3 8 9 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_2 G r2_7))
                          · exact Or.inr (fast10 9140569610785 0 1 7 6 9 5 4 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 11503055471905 0 1 6 7 2 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 57690007378465 0 1 11 10 4 5 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 11501981746465 0 1 6 3 2 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 57608404245025 0 1 11 10 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
    · rcases e53 G with r7_9|b7_9
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 53212367888640 2 3 11 5 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
        · rcases e37 G with r4_7|b4_7
          · rcases e33 G with r3_9|b3_9
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 590392669185 0 5 3 2 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 140738370565665 0 1 7 6 4 2 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_0 G r0_5))
                · rcases e34 G with r3_10|b3_10
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 150849006735360 3 8 9 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_3 G r3_10))
                    · exact Or.inr (fast10 95074268518945 0 1 7 6 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 93022381421185 0 2 3 10 11 6 7 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_1 G b1_7) b1_9 (b9_8 G) (b8_0 G b0_8))
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 140738370565665 0 1 7 6 4 2 3 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_0 G r0_5))
              · exact Or.inr (fast10 95138693028385 0 1 7 6 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 169343989449505 0 1 2 8 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e11 G with r1_3|b1_3
        · exact Or.inl (fast9 140739477845025 0 1 3 2 4 6 7 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_0 G r0_5))
        · exact Or.inr (fast10 169760595653665 0 1 3 2 8 9 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))

theorem b910_583 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (_b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (_r5_11 : G.red 5 11) (b1_2 : G.blue 1 2) (b1_10 : G.blue 1 10) (b2_8 : G.blue 2 8) (r0_5 : G.red 0 5) (_b1_8 : G.blue 1 8) (b2_4 : G.blue 2 4) (r6_10 : G.red 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e15 G with r1_7|b1_7
  · exact Or.inl (fast9 94558932713505 0 1 7 3 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
  · rcases e9 G with r0_11|b0_11
    · rcases e11 G with r1_3|b1_3
      · exact Or.inl (fast9 94559201144865 0 1 3 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
      · rcases e45 G with r5_9|b5_9
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 167333656024065 0 5 9 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_9 (r9_2 G r2_9) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 167350835892225 0 5 9 8 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e5 G with r0_7|b0_7
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 92947981819905 0 7 6 10 11 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                · rcases e51 G with r6_11|b6_11
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 167127179028225 0 5 4 6 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 167127499886625 0 1 4 5 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e48 G with r6_8|b6_8
                          · rcases e27 G with r2_11|b2_11
                            · exact Or.inl (fast9 111053159761665 0 5 4 6 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 167495793311745 0 7 4 5 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 167126427382785 0 7 3 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 132603631109665 0 1 7 4 5 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                          · rcases e43 G with r5_7|b5_7
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 167126427382785 0 7 3 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e41 G with r4_11|b4_11
                                · rcases e27 G with r2_11|b2_11
                                  · exact Or.inl (fast9 111053159761665 0 5 4 6 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                                  · exact Or.inr (fast10 95076234691600 1 4 5 2 11 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) (b5_2 G b2_5) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                                · exact Or.inr (fast10 132602825946145 0 1 3 2 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 10476872469025 0 1 4 5 7 6 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_0 G b0_2))
                      · exact Or.inr (fast10 9458396038945 0 1 7 6 5 4 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 95082858453025 0 1 7 6 11 10 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_8 (b8_0 G b0_8))
              · rcases e51 G with r6_11|b6_11
                · rcases e42 G with r5_6|b5_6
                  · rcases e48 G with r6_8|b6_8
                    · rcases e12 G with r1_4|b1_4
                      · exact Or.inl (fast9 167127499886625 0 1 4 5 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 70885103182080 2 3 7 11 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 167126960920065 0 5 4 7 3 2 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                            · exact Or.inr (fast10 148870546408225 0 1 2 3 8 9 10 11 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_0 G b0_7))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 167487138631680 3 7 6 8 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11))
                          · exact Or.inr (fast10 4770249275425 0 1 4 10 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e19 G with r1_11|b1_11
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 60474592346145 0 1 11 3 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                        · exact Or.inr (fast10 7115301532705 0 1 3 2 4 10 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 57555397146145 0 1 11 10 9 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 363621463585 0 1 3 8 9 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 148870696813345 0 1 2 3 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
        · rcases e51 G with r6_11|b6_11
          · rcases e48 G with r6_8|b6_8
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 158701308621825 0 5 3 2 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_0 G r0_11))
              · rcases e54 G with r7_10|b7_10
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 158628009181185 0 5 4 9 8 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_0 G r0_11))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 88615495414785 0 5 3 2 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 167127499886625 0 1 4 5 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 52778296169505 0 1 11 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 75868040340225 0 3 2 11 10 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 57608404248865 0 1 11 10 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 132668654105185 0 2 3 6 7 1 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_6 (b6_7 G) (b7_1 G b1_7) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e37 G with r4_7|b4_7
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 76520867508225 0 5 3 11 10 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 167424101986305 0 5 3 9 8 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 167127702331425 0 1 6 4 5 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 167127752589345 0 1 4 3 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 167561507569665 0 5 4 6 8 9 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_10 (r10_11 G) (r11_0 G r0_11))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 167127749444865 0 5 4 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                        · exact Or.inr (fast10 130041563449360 1 4 5 9 8 10 11 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) (b7_1 G b1_7))
                                  · exact Or.inr (fast10 151321417484065 0 1 6 7 5 4 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                            · exact Or.inr (fast10 167568154573345 0 1 3 4 5 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                        · exact Or.inr (fast10 167568959867425 0 1 7 4 5 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                      · exact Or.inr (fast10 167607681813025 0 1 7 6 5 4 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                · rcases e14 G with r1_6|b1_6
                  · rcases e28 G with r3_4|b3_4
                    · exact Or.inl (fast9 92360647667745 0 1 6 10 11 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 4832651418145 0 1 7 10 8 9 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 6005497334305 0 1 6 7 10 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
            · rcases e41 G with r4_11|b4_11
              · rcases e5 G with r0_7|b0_7
                · rcases e27 G with r2_11|b2_11
                  · exact Or.inl (fast9 111053159761665 0 5 4 6 10 11 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_7 (r7_0 G r0_7))
                  · exact Or.inr (fast10 169686161885200 1 7 6 8 9 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_1 G b1_10))
                · exact Or.inr (fast10 518238057505 0 1 3 2 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 148868734454305 0 1 7 6 8 9 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_0 G b0_2))
          · exact Or.inr (fast10 95039917722145 0 1 7 6 11 10 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
    · rcases e33 G with r3_9|b3_9
      · rcases e44 G with r5_8|b5_8
        · exact Or.inl (fast9 57828068167680 3 7 11 10 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9))
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 94559201144865 0 1 3 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
          · exact Or.inr (fast10 186397292311585 0 1 3 2 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e42 G with r5_6|b5_6
        · rcases e43 G with r5_7|b5_7
          · rcases e48 G with r6_8|b6_8
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 95212029354240 2 3 5 7 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_2 G r2_9))
              · rcases e45 G with r5_9|b5_9
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 167495793315840 3 7 4 5 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_3 G r3_11))
                  · exact Or.inr (fast10 186333666764065 0 1 7 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e11 G with r1_3|b1_3
                  · exact Or.inl (fast9 94559201144865 0 1 3 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · exact Or.inr (fast10 186332867802145 0 1 3 2 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186389568189985 0 1 7 6 8 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_2 G b2_8) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186368030766625 0 1 7 5 4 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 185852702885665 0 1 7 6 5 4 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_584 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (r5_11 : G.red 5 11) (b1_2 : G.blue 1 2) (b1_10 : G.blue 1 10) (b2_8 : G.blue 2 8) (r0_5 : G.red 0 5) (b1_8 : G.blue 1 8) (b2_4 : G.blue 2 4) (b6_10 : G.blue 6 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e43 G with r5_7|b5_7
  · rcases e52 G with r7_8|b7_8
    · rcases e25 G with r2_9|b2_9
      · exact Or.inl (fast9 53431377404160 2 3 11 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9))
      · rcases e45 G with r5_9|b5_9
        · rcases e41 G with r4_11|b4_11
          · rcases e8 G with r0_10|b0_10
            · exact Or.inl (fast9 150857876701185 0 5 9 8 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 150994682323200 2 3 7 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10))
              · rcases e19 G with r1_11|b1_11
                · exact Or.inl (fast9 53358082916385 0 1 11 4 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                · rcases e1 G with r0_3|b0_3
                  · rcases e15 G with r1_7|b1_7
                    · exact Or.inl (fast9 141099077701665 0 1 7 8 9 5 4 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_0 G r0_3))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e46 G with r5_10|b5_10
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 141108739018785 0 1 4 5 9 8 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
                          · rcases e33 G with r3_9|b3_9
                            · exact Or.inl (fast9 74322096230400 3 5 10 11 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9))
                            · rcases e13 G with r1_5|b1_5
                              · exact Or.inl (fast9 92361245233185 0 1 5 10 11 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_4 G r4_11) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                              · exact Or.inr (fast10 9241312318480 1 5 4 2 3 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_1 G b1_7))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 123434769588225 0 3 8 9 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                            · exact Or.inr (fast10 5124488857360 1 7 6 10 5 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9))
                          · exact Or.inr (fast10 11365365843745 0 1 7 6 9 8 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) b2_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 11648829359905 0 1 7 6 5 4 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                  · rcases e42 G with r5_6|b5_6
                    · rcases e37 G with r4_7|b4_7
                      · rcases e23 G with r2_7|b2_7
                        · rcases e46 G with r5_10|b5_10
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 131942747354145 0 1 3 2 7 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_4 G r4_7) r4_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 53294476304640 2 3 11 4 5 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 53212907577600 2 3 11 4 8 9 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) (r7_2 G r2_7))
                                · exact Or.inr (fast10 57617070729505 0 1 11 10 6 9 8 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 105852022759680 2 3 5 9 8 11 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_2 G r2_7))
                            · exact Or.inr (fast10 94781346195745 0 1 9 8 11 10 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                        · rcases e59 G with r9_11|b9_11
                          · rcases e48 G with r6_8|b6_8
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 106070008930560 2 3 5 4 7 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 141245461573665 0 1 3 7 6 8 9 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_0 G r0_5))
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 131942814277665 0 1 4 6 7 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 123579976392960 2 3 7 6 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_2 G r2_5))
                                      · rcases e28 G with r3_4|b3_4
                                        · exact Or.inl (fast9 92803911782400 3 4 5 10 11 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7))
                                        · exact Or.inr (fast10 57176308164385 0 1 11 10 6 7 2 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) b2_5 (b5_4 G) (b4_3 G b3_4) (b3_0 G b0_3))
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 123579975893025 0 1 7 6 8 9 11 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_3 G r3_11) r3_5 (r5_0 G r0_5))
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 123735124434945 0 5 4 6 7 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 9458398135585 0 1 7 6 2 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 57546236799265 0 1 11 10 9 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 94848027765025 0 1 8 9 11 10 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 5787301226785 0 1 8 9 10 6 7 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 5785429518625 0 1 8 9 10 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
          · rcases e1 G with r0_3|b0_3
            · rcases e15 G with r1_7|b1_7
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 361723564065 0 1 7 8 9 5 4 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_3 G r3_6) (r3_0 G r0_3))
                · rcases e2 G with r0_4|b0_4
                  · rcases e13 G with r1_5|b1_5
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 129743186380065 0 1 7 3 2 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 111052976320545 0 1 5 4 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 88405613494305 0 1 5 3 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 94560017006625 0 1 5 3 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                              · exact Or.inr (fast10 94847776102945 0 1 8 9 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 111338605484065 0 1 8 9 10 11 4 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_6 (b6_0 G b0_6))
                    · exact Or.inr (fast10 76592254777360 1 5 4 11 10 6 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (fast10 167413648352545 0 1 8 9 2 3 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
              · rcases e33 G with r3_9|b3_9
                · rcases e21 G with r2_5|b2_5
                  · rcases e5 G with r0_7|b0_7
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 150635077247745 0 3 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e19 G with r1_11|b1_11
                        · exact Or.inl (fast9 52779115037985 0 1 11 3 2 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                        · rcases e42 G with r5_6|b5_6
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 517816411425 0 1 4 5 2 3 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 140739960141345 0 1 6 4 5 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 517917188865 0 3 2 5 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                · exact Or.inr (fast10 169695030806305 0 1 7 6 9 8 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) b2_4 b4_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 11648829359905 0 1 7 6 5 4 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 132231993885985 0 1 8 9 2 4 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_4 b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 93085421144080 1 7 6 10 11 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_1 G b1_9))
                · exact Or.inr (fast10 93020989327120 1 7 6 10 11 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
            · rcases e42 G with r5_6|b5_6
              · rcases e49 G with r6_9|b6_9
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 53211550982400 2 3 11 7 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                  · exact Or.inr (fast10 111338446104865 0 1 8 9 10 11 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 130030219340065 0 1 8 9 6 10 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 5785429518625 0 1 8 9 10 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
        · rcases e15 G with r1_7|b1_7
          · rcases e9 G with r0_11|b0_11
            · rcases e30 G with r3_6|b3_6
              · rcases e26 G with r2_10|b2_10
                · exact Or.inl (fast9 148434951624225 0 1 7 6 3 2 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                · rcases e28 G with r3_4|b3_4
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150633989947425 0 1 7 3 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 158330589238305 0 1 7 2 3 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 11285183203105 0 1 8 9 5 4 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                  · rcases e23 G with r2_7|b2_7
                    · exact Or.inl (fast9 158330589238305 0 1 7 2 3 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 11212167669520 1 8 9 5 4 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_1 G b1_10))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 129743254290465 0 1 7 6 4 10 11 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_0 G r0_5))
                · exact Or.inr (fast10 7984484096545 0 1 8 9 5 4 10 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
            · rcases e37 G with r4_7|b4_7
              · rcases e32 G with r3_8|b3_8
                · rcases e1 G with r0_3|b0_3
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 18112599585 0 1 7 8 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · exact Or.inr (fast10 186105367758625 0 1 8 9 5 4 2 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186259852239745 0 3 2 4 5 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) (b8_1 G b1_8) b1_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186380113560865 0 1 8 3 2 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 186094361903905 0 1 2 9 5 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 6005245676065 0 1 7 6 10 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
    · rcases e19 G with r1_11|b1_11
      · rcases e1 G with r0_3|b0_3
        · rcases e46 G with r5_10|b5_10
          · exact Or.inl (fast9 57176875241505 0 1 11 10 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
          · exact Or.inr (fast10 7921371515425 0 1 9 8 7 6 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
        · rcases e42 G with r5_6|b5_6
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 52778296169505 0 1 11 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
            · exact Or.inr (fast10 148658850933025 0 1 9 8 7 6 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 5785429518625 0 1 8 9 10 6 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
      · rcases e42 G with r5_6|b5_6
        · rcases e45 G with r5_9|b5_9
          · rcases e33 G with r3_9|b3_9
            · rcases e44 G with r5_8|b5_8
              · rcases e46 G with r5_10|b5_10
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 95211429826560 3 7 6 4 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_6 G) (r6_4 G r4_6) r4_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_3 G r3_9))
                  · exact Or.inr (fast10 148658851482145 0 1 9 8 7 6 10 11 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_0 G b0_2))
                · exact Or.inr (fast10 7921371515425 0 1 9 8 7 6 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
              · exact Or.inr (fast10 57206372895265 0 1 11 10 6 7 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
            · exact Or.inr (fast10 57756119767585 0 1 11 10 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 3806759291425 0 1 10 6 7 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
        · exact Or.inr (fast10 3596624661025 0 1 10 9 8 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
  · exact Or.inr (fast10 5787309640225 0 1 8 9 10 6 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))

theorem b910_585 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (r5_11 : G.red 5 11) (b1_2 : G.blue 1 2) (b1_10 : G.blue 1 10) (b2_8 : G.blue 2 8) (b0_5 : G.blue 0 5) (r3_8 : G.red 3 8) (r7_9 : G.red 7 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e41 G with r4_11|b4_11
  · rcases e50 G with r6_10|b6_10
    · exact Or.inl (fast9 111641033379840 3 5 4 6 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_3 G r3_8))
    · rcases e37 G with r4_7|b4_7
      · rcases e26 G with r2_10|b2_10
        · exact Or.inl (fast9 150922205733120 2 3 8 9 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_2 G r2_10))
        · rcases e39 G with r4_9|b4_9
          · rcases e8 G with r0_10|b0_10
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 150647862607905 0 1 8 3 5 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 150643667185665 0 8 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 150635027914785 0 1 6 4 5 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 150635077251105 0 1 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 150633906062625 0 1 7 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e51 G with r6_11|b6_11
                          · exact Or.inl (fast9 123434516947200 2 3 8 9 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
                          · exact Or.inr (fast10 132604263150145 0 2 3 1 7 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 151067690483745 0 1 7 3 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 5940823263265 0 1 7 6 10 9 8 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 9459251544865 0 1 2 4 5 7 6 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 123435370225920 2 3 8 9 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 57764997304320 3 5 11 10 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) r7_9 (r9_8 G) (r8_3 G r3_8))
                · rcases e15 G with r1_7|b1_7
                  · rcases e9 G with r0_11|b0_11
                    · exact Or.inl (fast9 158764280266785 0 1 7 3 8 9 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_0 G r0_11))
                    · rcases e43 G with r5_7|b5_7
                      · rcases e42 G with r5_6|b5_6
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 88550152814625 0 1 7 3 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 106206762135585 0 1 7 4 5 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 111640211558400 3 5 6 7 10 11 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_4 G r4_11) r4_9 (r9_8 G) (r8_3 G r3_8))
                              · exact Or.inr (fast10 9021422109985 0 1 9 8 2 6 7 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 186040911922465 0 1 9 8 2 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 11220443268385 0 1 9 8 2 6 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 9303782655265 0 1 7 6 2 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
          · rcases e15 G with r1_7|b1_7
            · rcases e23 G with r2_7|b2_7
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150633905083425 0 1 7 2 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 106206762135585 0 1 7 4 5 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e6 G with r0_8|b0_8
                      · exact Or.inl (fast9 123184836083745 0 1 7 6 4 5 11 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) r3_8 (r8_0 G r0_8))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158330620695585 0 1 7 2 3 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
                          · rcases e11 G with r1_3|b1_3
                            · rcases e4 G with r0_6|b0_6
                              · exact Or.inl (fast9 140738989274145 0 1 3 2 7 4 5 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_0 G r0_6))
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 95148358963200 3 5 4 6 11 10 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_3 G r3_8))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 141026752078080 2 3 8 9 7 4 5 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_6 G r6_11) (r6_2 G r2_6))
                                  · exact Or.inr (fast10 7178310714145 0 1 2 6 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 186113820161665 0 5 4 9 8 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 11358199743265 0 1 2 8 9 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_0 G b0_10))
                    · rcases e43 G with r5_7|b5_7
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 105842380120320 2 3 8 9 7 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6))
                        · exact Or.inr (fast10 95137898758945 0 1 2 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 11358199743265 0 1 2 8 9 4 5 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 7178059055905 0 1 2 7 6 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 6078262216225 0 1 7 6 10 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_2 G b2_10) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
      · exact Or.inr (fast10 6960123020065 0 1 2 8 9 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
  · rcases e22 G with r2_6|b2_6
    · exact Or.inl (fast9 105842380120320 2 3 8 9 7 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_2 G r2_6))
    · rcases e50 G with r6_10|b6_10
      · exact Or.inl (fast9 111641033379840 3 5 4 6 10 11 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_3 G r3_8))
      · exact Or.inr (fast10 148657519789345 0 1 9 8 2 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 b6_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))

theorem b910_586 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (r5_11 : G.red 5 11) (b1_2 : G.blue 1 2) (b1_10 : G.blue 1 10) (b2_8 : G.blue 2 8) (b0_5 : G.blue 0 5) (r3_8 : G.red 3 8) (b7_9 : G.blue 7 9) (r4_10 : G.red 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e42 G with r5_6|b5_6
  · rcases e39 G with r4_9|b4_9
    · exact Or.inl (fast9 95147537141760 3 5 6 7 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_3 G r3_8))
    · rcases e22 G with r2_6|b2_6
      · rcases e37 G with r4_7|b4_7
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 88250998268160 2 3 8 9 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_6 G) (r6_2 G r2_6))
          · rcases e11 G with r1_3|b1_3
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 150633184637985 0 1 3 2 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e9 G with r0_11|b0_11
                · exact Or.inl (fast9 158331912533025 0 1 3 2 6 5 4 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_7 r7_11 (r11_0 G r0_11))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 140739995907105 0 1 3 2 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e48 G with r6_8|b6_8
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 76519258333440 2 3 5 11 10 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9))
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 113537617240320 2 3 8 9 5 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_2 G r2_6))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 654567616545 0 1 3 5 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 93013542113280 3 5 4 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9))
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 105593789755425 0 1 3 4 5 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 129761853907200 2 3 5 8 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_4 G r4_8) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                                      · exact Or.inr (fast10 186195429966625 0 1 2 3 9 4 5 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186195428983585 0 1 2 3 9 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 186332867805985 0 1 2 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 148435488875280 1 3 2 6 7 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_5 G r5_11) (r5_1 G r1_5))
                        · exact Or.inr (fast10 186197153677345 0 1 5 4 9 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186334555685665 0 1 2 3 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 130313613816865 0 1 3 2 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
        · rcases e51 G with r6_11|b6_11
          · rcases e27 G with r2_11|b2_11
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 158619707777280 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
              · rcases e9 G with r0_11|b0_11
                · rcases e50 G with r6_10|b6_10
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 158331943736865 0 1 4 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 167125871707425 0 1 5 3 2 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 111703546425600 2 6 5 4 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 158330589234465 0 1 7 3 2 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 167413620875520 2 3 8 9 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 167125858071585 0 1 3 2 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                · exact Or.inr (fast10 436067709985 0 1 3 2 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 654003365665 0 1 4 7 6 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                  · exact Or.inr (fast10 6960123020065 0 1 2 8 9 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                · rcases e30 G with r3_6|b3_6
                  · rcases e14 G with r1_6|b1_6
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 115448779133985 0 1 6 2 3 11 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_0 G r0_10))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 131941486113825 0 1 3 2 6 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_5 G r5_6) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_0 G r0_4))
                          · rcases e5 G with r0_7|b0_7
                            · exact Or.inl (fast9 140739995907105 0 1 3 2 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_0 G r0_7))
                            · rcases e48 G with r6_8|b6_8
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 88613888996385 0 1 3 2 11 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) r5_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 111703630291200 2 3 5 4 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_2 G r2_9))
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 87999725909025 0 1 3 2 11 5 4 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_6 r6_8 (r8_0 G r0_8))
                                      · rcases e59 G with r9_11|b9_11
                                        · exact Or.inl (fast9 111566224891920 1 3 5 4 10 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_1 G r1_6))
                                        · rcases e4 G with r0_6|b0_6
                                          · exact Or.inl (fast9 96757181002785 0 1 3 2 11 5 4 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_6 G r6_10) (r6_0 G r0_6))
                                          · rcases e44 G with r5_8|b5_8
                                            · exact Or.inl (fast9 75900820792080 1 3 2 11 10 4 5 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_8 (r8_6 G r6_8) (r6_1 G r1_6))
                                            · exact Or.inr (fast10 76100822106145 0 1 9 11 10 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 186180256006945 0 1 2 8 9 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186059715837985 0 1 9 5 4 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186113820161665 0 5 4 9 8 2 3 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_1 G b1_3) b1_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186333991862305 0 1 6 7 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186368915882785 0 1 2 3 6 7 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) b4_9 b9_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 76375267017505 0 1 2 11 10 8 9 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 111070130275105 0 1 2 8 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
      · rcases e19 G with r1_11|b1_11
        · rcases e54 G with r7_10|b7_10
          · rcases e1 G with r0_3|b0_3
            · exact Or.inl (fast9 57176876224545 0 1 11 10 4 5 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
            · rcases e27 G with r2_11|b2_11
              · rcases e37 G with r4_7|b4_7
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 167415493566720 2 3 8 9 6 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_7 r7_10 (r10_11 G) (r11_2 G r2_11))
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 53431008325665 0 1 11 5 4 7 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_4 G) r4_7 (r7_3 G r3_7) r3_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 158619707777280 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 52817198088225 0 1 11 4 5 6 7 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_0 G r0_8))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 130332194181120 3 5 4 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 167139816710400 2 3 8 7 6 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11))
                              · exact Or.inr (fast10 76100243859745 0 1 9 11 10 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 148847806972705 0 1 2 6 7 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 3661325838625 0 1 10 8 9 4 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 74219025663265 0 1 10 11 2 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) b2_6 (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 7178310714145 0 1 2 6 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
        · rcases e43 G with r5_7|b5_7
          · rcases e11 G with r1_3|b1_3
            · rcases e20 G with r2_4|b2_4
              · rcases e54 G with r7_10|b7_10
                · rcases e51 G with r6_11|b6_11
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 9897876206625 0 1 3 2 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_0 G r0_10))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 132229248917760 2 3 8 9 6 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_5 G r5_6) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 140740028347425 0 1 3 2 4 5 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 r6_11 (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 88250713186560 2 3 8 9 11 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e45 G with r5_9|b5_9
                              · exact Or.inl (fast9 9085841383680 2 3 8 9 5 6 7 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_2 G r2_4))
                              · rcases e48 G with r6_8|b6_8
                                · exact Or.inl (fast9 131955696410880 2 3 8 6 7 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) r5_11 (r11_10 G) (r10_4 G r4_10) (r4_2 G r2_4))
                                · exact Or.inr (fast10 57747826081825 0 1 11 10 8 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 76098241660705 0 1 9 11 10 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 95137898758945 0 1 2 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 7178310714145 0 1 2 6 7 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 3661051267105 0 1 10 8 9 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 95137831662145 0 2 3 1 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 3661618350625 0 1 10 8 9 4 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
  · rcases e27 G with r2_11|b2_11
    · rcases e9 G with r0_11|b0_11
      · rcases e20 G with r2_4|b2_4
        · rcases e14 G with r1_6|b1_6
          · exact Or.inl (fast9 158330807342625 0 1 6 7 3 2 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_0 G r0_11))
          · rcases e49 G with r6_9|b6_9
            · exact Or.inl (fast9 123434768605440 2 3 8 9 6 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4))
            · rcases e41 G with r4_11|b4_11
              · rcases e28 G with r3_4|b3_4
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 158344824636705 0 1 8 3 2 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 158482263590145 0 9 8 3 2 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 158330555561505 0 1 7 6 4 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_0 G r0_11))
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 158331942880545 0 1 5 3 2 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 158619707777280 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 95211959251200 2 4 6 7 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_2 G r2_9))
                              · rcases e11 G with r1_3|b1_3
                                · rcases e54 G with r7_10|b7_10
                                  · exact Or.inl (fast9 167127747474465 0 1 3 2 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e59 G with r9_11|b9_11
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 105915907387425 0 1 3 8 9 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 6959870378785 0 1 2 8 9 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 113612783878945 0 1 2 8 9 11 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 167415510278400 2 3 8 9 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
                                    · exact Or.inr (fast10 8132682069025 0 1 3 2 8 9 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                  · rcases e51 G with r6_11|b6_11
                                    · rcases e59 G with r9_11|b9_11
                                      · rcases e54 G with r7_10|b7_10
                                        · exact Or.inl (fast9 97046766362880 2 3 8 9 11 6 7 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_7 G) r7_10 (r10_4 G r4_10) (r4_2 G r2_4))
                                        · exact Or.inr (fast10 8132682069025 0 1 3 2 8 9 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 130313613816865 0 1 3 2 8 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 148868022940705 0 1 3 2 8 9 10 11 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_0 G b0_5))
                      · exact Or.inr (fast10 6006673261345 0 1 2 3 10 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                · exact Or.inr (fast10 370502371105 0 1 6 7 9 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 113838163036705 0 1 6 5 4 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
        · exact Or.inr (fast10 3661049170465 0 1 10 8 9 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
      · rcases e28 G with r3_4|b3_4
        · rcases e12 G with r1_4|b1_4
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 88613769672225 0 1 4 5 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e23 G with r2_7|b2_7
              · rcases e4 G with r0_6|b0_6
                · exact Or.inl (fast9 123147605202465 0 1 4 5 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                · rcases e30 G with r3_6|b3_6
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 150634787718945 0 1 4 3 6 7 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 106206544032000 2 7 6 4 5 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9))
                      · rcases e41 G with r4_11|b4_11
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 158619707777280 2 3 8 9 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                          · rcases e54 G with r7_10|b7_10
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 141027758711040 2 3 8 9 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_2 G r2_7))
                              · rcases e1 G with r0_3|b0_3
                                · exact Or.inl (fast9 87962947917345 0 1 4 5 11 2 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) r2_7 (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                · rcases e20 G with r2_4|b2_4
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 88251249926400 2 3 8 9 11 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_5 G r5_11) (r5_4 G) r4_6 (r6_7 G) (r7_2 G r2_7))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 113252001530640 1 4 2 3 5 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_1 G r1_6))
                                      · exact Or.inr (fast10 113628778899745 0 1 6 7 9 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                                  · exact Or.inr (fast10 11585512014625 0 1 2 4 5 6 7 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 186180513563425 0 1 2 8 9 5 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 176284374729505 0 1 2 8 9 7 6 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_0 G b0_11))
                  · exact Or.inr (fast10 186334555685665 0 1 2 3 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e41 G with r4_11|b4_11
                · rcases e39 G with r4_9|b4_9
                  · rcases e34 G with r3_10|b3_10
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 158701309927680 2 3 5 4 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_2 G r2_11))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 88549347505185 0 1 3 2 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_5 G r5_11) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 129744675090465 0 1 3 5 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 74257134981120 3 5 10 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_3 G r3_8))
                              · exact Or.inr (fast10 186179978789665 0 1 2 8 9 7 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186398728533025 0 1 3 2 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 6006673261345 0 1 2 3 10 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                  · exact Or.inr (fast10 186368385286945 0 1 2 7 6 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 151321452151585 0 1 2 7 6 5 4 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
          · exact Or.inr (fast10 186334560059425 0 1 4 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 3574863534625 0 1 10 9 7 6 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 76375417422625 0 1 2 11 10 8 9 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))

theorem b910_587 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (r5_11 : G.red 5 11) (b1_2 : G.blue 1 2) (b1_10 : G.blue 1 10) (b2_8 : G.blue 2 8) (b0_5 : G.blue 0 5) (r3_8 : G.red 3 8) (b7_9 : G.blue 7 9) (b4_10 : G.blue 4 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e30 G with r3_6|b3_6
  · rcases e14 G with r1_6|b1_6
    · rcases e50 G with r6_10|b6_10
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 106206007160865 0 1 6 4 5 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e23 G with r2_7|b2_7
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 123146972251425 0 1 6 3 2 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
            · rcases e43 G with r5_7|b5_7
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150634761307425 0 1 6 3 2 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) (r3_2 G) r2_7 (r7_5 G r5_7) r5_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 148724349477120 2 3 8 9 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 75881712656640 2 3 8 11 10 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 r8_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 105555051190305 0 1 6 4 5 11 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 132310773605185 0 3 2 1 9 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 141027758711040 2 3 8 9 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_2 G r2_7))
                · exact Or.inr (fast10 3888678963745 0 1 10 4 5 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) (b2_0 G b0_2))
          · rcases e1 G with r0_3|b0_3
            · rcases e41 G with r4_11|b4_11
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 88477456699425 0 1 6 7 11 5 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) r5_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                · rcases e57 G with r8_11|b8_11
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 88477450801185 0 1 6 7 11 4 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                    · rcases e51 G with r6_11|b6_11
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 88467786995745 0 1 6 4 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 105849528225825 0 1 6 9 8 11 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                          · exact Or.inr (fast10 9239643357985 0 1 2 7 6 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 113938060018465 0 1 2 7 6 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 132311847338785 0 1 2 7 9 8 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 b7_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 148804521755425 0 1 2 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
            · rcases e51 G with r6_11|b6_11
              · rcases e42 G with r5_6|b5_6
                · rcases e41 G with r4_11|b4_11
                  · rcases e49 G with r6_9|b6_9
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 95147068231680 3 7 5 4 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_3 G r3_8))
                      · exact Or.inr (fast10 5723051698465 0 1 9 8 10 4 5 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 9239643357985 0 1 2 7 6 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 148804521755425 0 1 2 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 9523106874145 0 1 2 7 6 5 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 113491373500705 0 1 9 7 6 11 10 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
      · exact Or.inr (fast10 9158609404705 0 1 2 8 9 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
    · rcases e28 G with r3_4|b3_4
      · rcases e9 G with r0_11|b0_11
        · rcases e22 G with r2_6|b2_6
          · rcases e21 G with r2_5|b2_5
            · rcases e15 G with r1_7|b1_7
              · exact Or.inl (fast9 158330589234465 0 1 7 3 2 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
              · rcases e34 G with r3_10|b3_10
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 158331942884385 0 1 5 2 3 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                  · rcases e12 G with r1_4|b1_4
                    · exact Or.inl (fast9 158331943740705 0 1 4 5 2 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 123435370225920 2 3 8 9 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 106207362904320 2 5 4 6 7 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 158331944973345 0 1 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 88250431054080 2 3 8 9 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                                · exact Or.inr (fast10 132375198118945 0 1 3 2 8 9 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 132217727157025 0 1 2 9 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 9158609404705 0 1 2 8 9 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 9093262177825 0 1 7 9 8 2 3 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 8067082619425 0 1 6 7 9 8 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_0 G b0_2))
          · exact Or.inr (fast10 9239895016225 0 1 2 6 7 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
        · rcases e43 G with r5_7|b5_7
          · rcases e38 G with r4_8|b4_8
            · rcases e22 G with r2_6|b2_6
              · rcases e34 G with r3_10|b3_10
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 71023025660160 2 3 5 11 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_2 G r2_9))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 129761852739840 2 5 4 8 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                    · exact Or.inr (fast10 186162194417185 0 1 6 7 9 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_2 G b2_9) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186187956389665 0 1 6 7 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 9239895016225 0 1 2 6 7 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 186179972694145 0 5 4 8 9 7 6 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6) b1_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186179860824865 0 1 2 8 9 7 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_7 G b7_9) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 370502371105 0 1 6 7 9 8 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
  · exact Or.inr (fast10 9278834950945 0 1 2 3 6 7 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_9 b9_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))

theorem b910_588 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (r5_11 : G.red 5 11) (b1_2 : G.blue 1 2) (b1_10 : G.blue 1 10) (b2_8 : G.blue 2 8) (b0_5 : G.blue 0 5) (b3_8 : G.blue 3 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e41 G with r4_11|b4_11
  · rcases e22 G with r2_6|b2_6
    · rcases e59 G with r9_11|b9_11
      · rcases e37 G with r4_7|b4_7
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 105916195610880 2 3 5 8 9 11 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) r9_11 (r11_4 G r4_11) r4_7 (r7_6 G) (r6_2 G r2_6))
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 88405613748480 2 3 5 4 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
            · rcases e9 G with r0_11|b0_11
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 158331657798945 0 1 5 3 2 6 7 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) r4_11 (r11_0 G r0_11))
                · rcases e40 G with r4_10|b4_10
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 158331878986785 0 1 6 2 3 5 4 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_0 G r0_11))
                    · rcases e39 G with r4_9|b4_9
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 106070008930560 2 3 5 4 7 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                        · rcases e43 G with r5_7|b5_7
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 158331913516065 0 1 3 2 6 4 5 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_11 (r11_0 G r0_11))
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 158619591340065 0 1 8 9 4 5 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_7 r7_11 (r11_0 G r0_11))
                              · rcases e15 G with r1_7|b1_7
                                · exact Or.inl (fast9 158330589234465 0 1 7 3 2 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 92773595685120 2 3 5 10 11 9 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) r4_7 (r7_6 G) (r6_2 G r2_6))
                                  · rcases e51 G with r6_11|b6_11
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 123516971393280 2 3 5 4 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                                      · rcases e28 G with r3_4|b3_4
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 111259138924800 2 3 9 4 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_4 G r4_9) r4_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_2 G r2_6))
                                          · exact Or.inr (fast10 113822052424225 0 1 6 7 8 11 10 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 6619676580385 0 1 6 7 8 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 150656306397985 0 1 2 3 8 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                          · rcases e50 G with r6_10|b6_10
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 158331377759265 0 1 3 2 6 7 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_0 G r0_11))
                              · rcases e27 G with r2_11|b2_11
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 158617443858465 0 1 8 9 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 158330589234465 0 1 7 3 2 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                      · rcases e19 G with r1_11|b1_11
                                        · exact Or.inl (fast9 61574379820065 0 1 11 2 3 7 6 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                        · rcases e38 G with r4_8|b4_8
                                          · exact Or.inl (fast9 123581395902720 2 3 5 4 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                                          · exact Or.inr (fast10 95073407152705 0 2 3 1 11 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 371642217025 0 2 3 1 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 76311244571425 0 1 2 11 10 9 8 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                            · exact Or.inr (fast10 8132933731105 0 1 2 3 8 9 10 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 167126361396225 0 7 6 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 363620348545 0 2 3 8 9 4 5 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_1 G b1_5) b1_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 158331878986785 0 1 6 2 3 5 4 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_0 G r0_11))
                      · rcases e53 G with r7_9|b7_9
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 132355208782080 2 3 5 4 7 9 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 r7_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                          · exact Or.inr (fast10 8819307004705 0 1 2 3 8 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e26 G with r2_10|b2_10
                            · rcases e50 G with r6_10|b6_10
                              · rcases e12 G with r1_4|b1_4
                                · exact Or.inl (fast9 158331943736865 0 1 4 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 362516394625 0 2 3 8 9 7 6 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_1 G b1_6) b1_4 (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 8819307004705 0 1 2 3 8 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 8818703034145 0 1 6 7 8 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 8827863384865 0 1 2 3 6 7 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 131960029119265 0 1 2 8 7 6 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
              · rcases e12 G with r1_4|b1_4
                · rcases e50 G with r6_10|b6_10
                  · rcases e39 G with r4_9|b4_9
                    · rcases e8 G with r0_10|b0_10
                      · exact Or.inl (fast9 115450738593825 0 1 4 5 3 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 87962662705185 0 1 4 5 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e48 G with r6_8|b6_8
                            · exact Or.inl (fast9 106070008930560 2 3 5 4 7 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_2 G r2_6))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 113252248015905 0 1 4 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 130293289263360 2 3 5 7 6 10 11 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_4 G r4_9) (r4_2 G r2_4))
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 123581395902720 2 3 5 4 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                                    · rcases e51 G with r6_11|b6_11
                                      · rcases e14 G with r1_6|b1_6
                                        · rcases e6 G with r0_8|b0_8
                                          · exact Or.inl (fast9 123733719340065 0 1 4 2 3 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                          · rcases e16 G with r1_8|b1_8
                                            · exact Or.inl (fast9 123735155819280 1 4 2 3 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                                            · rcases e7 G with r0_9|b0_9
                                              · exact Or.inl (fast9 141357691917345 0 1 4 2 3 7 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                                              · rcases e30 G with r3_6|b3_6
                                                · rcases e2 G with r0_4|b0_4
                                                  · exact Or.inl (fast9 123146972255265 0 1 6 2 3 7 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                                  · exact Or.inr (fast10 371642213185 0 3 2 1 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 727551853345 0 1 2 3 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 186398415388705 0 1 6 7 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 175945641509665 0 1 2 3 8 4 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_11 (b11_0 G b0_11))
                                  · exact Or.inr (fast10 11035790885665 0 1 2 3 4 5 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_8 b8_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 186324276749185 0 3 2 4 5 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186388702511905 0 1 2 3 8 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e33 G with r3_9|b3_9
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 123735327854625 0 1 4 5 3 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150635072931105 0 1 4 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e40 G with r4_10|b4_10
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 76074766967040 2 3 9 11 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 r9_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6))
                              · exact Or.inr (fast10 185840959505185 0 1 2 3 8 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_5 G b5_8) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 8819307004705 0 1 2 3 8 7 6 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                      · exact Or.inr (fast10 186188845564705 0 1 2 3 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186397292315425 0 1 2 3 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186397287998785 0 5 4 1 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e50 G with r6_10|b6_10
          · rcases e48 G with r6_8|b6_8
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 88615496720640 2 3 5 4 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
              · rcases e51 G with r6_11|b6_11
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 132377672355840 3 5 4 6 8 9 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7))
                  · exact Or.inr (fast10 8132531667745 0 1 2 3 8 9 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 111070130275105 0 1 2 8 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
            · rcases e26 G with r2_10|b2_10
              · rcases e9 G with r0_11|b0_11
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 164929012253985 0 1 5 3 2 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                  · rcases e33 G with r3_9|b3_9
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 115811514589440 2 3 5 8 9 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_2 G r2_10))
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 88405613748480 2 3 5 4 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6))
                        · rcases e49 G with r6_9|b6_9
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 123581395902720 2 3 5 4 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                            · rcases e51 G with r6_11|b6_11
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 158617555195425 0 1 8 9 3 2 6 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_4 G r4_6) r4_11 (r11_0 G r0_11))
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 158544532292865 0 8 9 3 2 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_11 (r11_0 G r0_11))
                                  · rcases e54 G with r7_10|b7_10
                                    · exact Or.inl (fast9 98271120072960 2 3 5 4 11 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_2 G r2_10))
                                    · exact Or.inr (fast10 8132531667745 0 1 2 3 8 9 10 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 111070130275105 0 1 2 8 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 436067713825 0 1 2 3 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                    · exact Or.inr (fast10 371643204385 0 1 2 3 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 186325431156865 0 5 4 7 6 8 9 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 4769689699105 0 1 2 10 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
          · exact Or.inr (fast10 6620820620065 0 1 2 3 8 10 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
      · rcases e12 G with r1_4|b1_4
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 87963484776225 0 1 4 5 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e50 G with r6_10|b6_10
            · rcases e8 G with r0_10|b0_10
              · exact Or.inl (fast9 115450738593825 0 1 4 5 3 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
              · rcases e49 G with r6_9|b6_9
                · rcases e20 G with r2_4|b2_4
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 70885586837760 2 3 5 11 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 87962662705185 0 1 4 5 11 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 111566081565505 0 3 2 1 10 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                  · exact Or.inr (fast10 76098241656865 0 1 9 11 10 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 130316438094625 0 1 2 3 8 10 11 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 132378022396705 0 1 2 3 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 113610486002305 0 2 3 8 9 11 10 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_1 G b1_10) b1_4 (b4_5 G) (b5_0 G b0_5))
    · rcases e37 G with r4_7|b4_7
      · rcases e43 G with r5_7|b5_7
        · rcases e39 G with r4_9|b4_9
          · rcases e54 G with r7_10|b7_10
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 76486509338880 2 3 5 11 10 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_2 G r2_9))
              · rcases e5 G with r0_7|b0_7
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 141027673731105 0 1 8 9 4 5 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 74256233222145 0 7 10 11 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_7 r7_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e48 G with r6_8|b6_8
                        · exact Or.inl (fast9 70950011347200 2 3 5 11 7 6 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                        · rcases e19 G with r1_11|b1_11
                          · exact Or.inl (fast9 52779112945185 0 1 11 5 3 2 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_5 G r5_11) (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) (r7_0 G r0_7))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e42 G with r5_6|b5_6
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 106134349881600 2 3 5 6 7 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 131943817884705 0 1 3 2 4 5 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_0 G r0_7))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e53 G with r7_9|b7_9
                                      · exact Or.inl (fast9 76383312748800 2 3 5 11 10 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_10 G) (r10_7 G r7_10) r7_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                                      · exact Or.inr (fast10 167651447944225 0 1 3 2 6 7 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 130120340288545 0 1 3 2 9 10 11 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 57544133343265 0 1 11 10 9 8 3 2 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_0 G b0_5))
                            · exact Or.inr (fast10 3594999400225 0 1 10 9 8 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) (b5_0 G b0_5))
                      · rcases e19 G with r1_11|b1_11
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 53294375780385 0 1 11 3 5 4 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                          · exact Or.inr (fast10 3596626757665 0 1 10 9 8 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 57543982938145 0 1 11 10 9 8 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                · rcases e19 G with r1_11|b1_11
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 53366317596705 0 1 11 3 7 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 133412425048320 2 3 5 4 9 8 11 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_7 G r7_11) r7_10 (r10_2 G r2_10))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 111631572476160 2 3 5 7 10 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                          · rcases e51 G with r6_11|b6_11
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 74103623454720 3 5 10 11 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_3 G r3_7))
                              · exact Or.inr (fast10 5723738540065 0 1 9 8 10 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 148870696813345 0 1 2 3 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                      · exact Or.inr (fast10 92593740347425 0 1 9 10 11 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 57546807212065 0 1 11 10 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
            · rcases e9 G with r0_11|b0_11
              · rcases e20 G with r2_4|b2_4
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 158617445955105 0 1 8 9 4 2 3 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4) (r2_3 G) r3_5 r5_11 (r11_0 G r0_11))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 158330807342625 0 1 6 7 3 2 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                    · rcases e40 G with r4_10|b4_10
                      · rcases e42 G with r5_6|b5_6
                        · rcases e38 G with r4_8|b4_8
                          · rcases e25 G with r2_9|b2_9
                            · exact Or.inl (fast9 106207364194560 2 3 5 6 7 11 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_4 G r4_11) r4_8 (r8_9 G) (r9_2 G r2_9))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 106069925372160 2 3 5 6 7 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                              · exact Or.inr (fast10 111567194593825 0 1 6 7 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 7113886204705 0 1 2 6 7 10 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 8132682072865 0 1 2 3 8 9 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                      · exact Or.inr (fast10 9302960591905 0 1 6 2 3 8 9 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 5722635569185 0 1 9 8 10 7 6 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 186043068339745 0 1 9 8 3 2 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e57 G with r8_11|b8_11
            · rcases e15 G with r1_7|b1_7
              · rcases e9 G with r0_11|b0_11
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 158845879997985 0 1 7 5 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 158330553464865 0 1 7 6 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
                    · exact Or.inr (fast10 74247110747425 0 1 10 11 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                · exact Or.inr (fast10 186113820157825 0 5 4 9 8 3 2 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_1 G b1_2) b1_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 580704101665 0 1 7 6 2 3 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 113820939404065 0 1 2 3 8 11 10 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 3597448275745 0 1 10 9 8 3 2 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
      · exact Or.inr (fast10 225614321185 0 1 9 8 3 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
  · exact Or.inr (fast10 148867872539425 0 1 2 3 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))

theorem b910_589 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (b5_11 : G.blue 5 11) (r2_6 : G.red 2 6) (r0_4 : G.red 0 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e18 G with r1_10|b1_10
  · exact Or.inl (fast9 73668756072225 0 1 10 11 7 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
  · rcases e8 G with r0_10|b0_10
    · exact Or.inl (fast9 150635076011265 0 4 5 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
    · rcases e32 G with r3_8|b3_8
      · rcases e19 G with r1_11|b1_11
        · exact Or.inl (fast9 52777724769825 0 1 11 7 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
        · rcases e10 G with r1_2|b1_2
          · exact Or.inl (fast9 105554534560545 0 1 2 6 7 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
          · rcases e38 G with r4_8|b4_8
            · rcases e59 G with r9_11|b9_11
              · exact Or.inl (fast9 123581395902720 2 3 5 4 8 9 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
              · rcases e52 G with r7_8|b7_8
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 129757560971520 2 3 8 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 654818034945 0 4 5 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 14873609505 0 1 8 3 2 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 53357609099520 2 3 11 7 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                            · rcases e37 G with r4_7|b4_7
                              · rcases e39 G with r4_9|b4_9
                                · rcases e26 G with r2_10|b2_10
                                  · exact Or.inl (fast9 151004342657280 2 3 5 4 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10))
                                  · rcases e50 G with r6_10|b6_10
                                    · exact Or.inl (fast9 132239509889280 2 3 4 9 8 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_6 G r6_10) (r6_2 G r2_6))
                                    · rcases e12 G with r1_4|b1_4
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 158331943736865 0 1 4 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                        · rcases e5 G with r0_7|b0_7
                                          · exact Or.inl (fast9 298903103265 0 1 4 9 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                                          · rcases e11 G with r1_3|b1_3
                                            · exact Or.inl (fast9 581515686945 0 1 3 2 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                            · exact Or.inr (fast10 132378022392385 0 2 3 1 8 9 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 74175578906880 2 3 10 11 7 8 9 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_2 G r2_6))
                                        · exact Or.inr (fast10 97199409306145 0 1 4 5 11 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 74321463025920 2 3 10 11 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                                    · rcases e15 G with r1_7|b1_7
                                      · exact Or.inl (fast9 75867242456865 0 1 7 11 10 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 129761852739840 2 5 4 8 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                                        · exact Or.inr (fast10 148804318792225 0 1 7 6 9 8 10 11 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 132229164800545 0 1 8 9 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 169614256832545 0 1 8 9 6 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e30 G with r3_6|b3_6
                          · rcases e49 G with r6_9|b6_9
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 92940559130880 2 3 4 10 11 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 298022694945 0 1 6 9 8 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 71022424838400 2 6 7 11 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
                                  · exact Or.inr (fast10 8350546135585 0 1 6 7 5 4 10 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
                            · rcases e20 G with r2_4|b2_4
                              · rcases e33 G with r3_9|b3_9
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 130032433516800 2 4 8 9 3 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                                  · exact Or.inr (fast10 111740175008545 0 1 2 3 10 11 5 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 169670376178465 0 1 2 3 9 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 11585260356385 0 1 2 4 5 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 9523644351265 0 1 2 3 6 7 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 134728835744545 0 1 2 3 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                · rcases e30 G with r3_6|b3_6
                  · rcases e14 G with r1_6|b1_6
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 113249756992545 0 1 6 2 3 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 88477450985505 0 1 6 7 11 3 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                        · rcases e43 G with r5_7|b5_7
                          · exact Or.inl (fast9 105555054646305 0 1 6 2 3 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 169696045318945 0 1 2 3 9 8 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e21 G with r2_5|b2_5
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 123508380360960 2 5 4 8 9 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                          · exact Or.inr (fast10 130314726840865 0 1 6 7 8 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 148868994959905 0 1 6 7 8 9 10 11 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5) (b2_0 G b0_2))
                      · exact Or.inr (fast10 134728835744545 0 1 2 3 4 5 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 169906305778465 0 1 2 3 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e53 G with r7_9|b7_9
              · rcases e34 G with r3_10|b3_10
                · rcases e16 G with r1_8|b1_8
                  · exact Or.inl (fast9 111065573179425 0 1 8 3 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                  · rcases e43 G with r5_7|b5_7
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 653995963905 0 4 5 7 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 362514296865 0 1 3 8 9 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e5 G with r0_7|b0_7
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 105915781558305 0 1 3 8 9 11 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 297292883745 0 1 7 9 8 3 2 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 169905489313825 0 1 7 6 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 57546816028705 0 1 11 10 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                            · exact Or.inr (fast10 11649115685665 0 1 2 7 6 5 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 169694166725185 0 2 3 1 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e30 G with r3_6|b3_6
                      · rcases e4 G with r0_6|b0_6
                        · rcases e48 G with r6_8|b6_8
                          · exact Or.inl (fast9 151068833157120 3 5 4 6 8 9 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_3 G r3_10))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 95211959251200 2 4 6 7 11 10 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_4 r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_3 G r3_10) r3_8 (r8_9 G) (r9_2 G r2_9))
                              · exact Or.inr (fast10 169623131521825 0 1 2 9 8 6 7 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 11649684865825 0 1 2 4 5 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 57546564370465 0 1 11 10 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 11035473363745 0 1 2 3 6 7 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 b8_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 132164740291105 0 1 9 8 4 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
              · rcases e14 G with r1_6|b1_6
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 92360646684705 0 1 6 10 11 7 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_5 (r5_4 G) (r4_0 G r0_4))
                  · exact Or.inr (fast10 64280783552545 0 1 11 5 4 8 9 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) b4_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 169695290785825 0 1 6 7 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
      · rcases e39 G with r4_9|b4_9
        · rcases e42 G with r5_6|b5_6
          · rcases e12 G with r1_4|b1_4
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 53366133039360 2 3 11 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8))
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 123516971393280 2 3 5 4 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6))
                · rcases e15 G with r1_7|b1_7
                  · exact Or.inl (fast9 70369675925025 0 1 7 11 3 2 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_5 G r5_6) (r5_4 G) (r4_0 G r0_4))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e20 G with r2_4|b2_4
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 588534469665 0 1 4 2 3 5 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 287855703585 0 1 8 9 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 92910464344320 2 3 5 10 11 7 6 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_2 G r2_4))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 53357609099520 2 3 11 7 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                                · exact Or.inr (fast10 95074205604385 0 1 7 5 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_5 G b5_7) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 92599501691425 0 1 9 10 11 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 169548137846305 0 1 9 8 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 130121201654305 0 1 7 6 9 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 95073400494625 0 1 4 5 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
          · rcases e15 G with r1_7|b1_7
            · rcases e52 G with r7_8|b7_8
              · rcases e20 G with r2_4|b2_4
                · rcases e46 G with r5_10|b5_10
                  · exact Or.inl (fast9 75867114534945 0 1 7 11 10 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) r2_4 (r4_0 G r0_4))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 14051538465 0 1 8 7 6 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 113250570688545 0 1 7 6 3 11 10 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_0 G r0_4))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 111051547441185 0 1 7 6 10 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
                            · rcases e12 G with r1_4|b1_4
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 590390449185 0 1 4 2 3 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e57 G with r8_11|b8_11
                                    · exact Or.inl (fast9 106135352988705 0 1 4 2 3 11 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 517912876065 0 1 4 2 3 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 74182781082145 0 1 10 11 5 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_6 b6_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 129758100735265 0 1 8 3 2 10 11 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 7112554158625 0 1 4 5 6 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 111338578811425 0 1 8 9 10 11 5 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 3815629691425 0 1 10 5 6 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 169548137846305 0 1 9 8 3 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 73703623793185 0 1 10 11 5 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 113284935096865 0 1 7 6 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 113490221373985 0 1 9 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))

theorem b910_590 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (b5_11 : G.blue 5 11) (r2_6 : G.red 2 6) (b0_4 : G.blue 0 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e11 G with r1_3|b1_3
  · rcases e32 G with r3_8|b3_8
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 150635077251105 0 1 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e52 G with r7_8|b7_8
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 654819274785 0 1 3 5 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 94572117500160 2 3 8 7 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_2 G r2_6))
            · rcases e45 G with r5_9|b5_9
              · exact Or.inl (fast9 53211582439680 2 3 11 7 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 (r6_2 G r2_6))
              · rcases e15 G with r1_7|b1_7
                · rcases e3 G with r0_5|b0_5
                  · exact Or.inl (fast9 18112599585 0 1 7 8 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_3 G r3_8) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                  · rcases e6 G with r0_8|b0_8
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 129783178801185 0 1 3 5 4 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_0 G r0_8))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 70958598008865 0 1 3 11 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 123735407342625 0 1 3 2 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 40893821985 0 1 3 2 6 4 5 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 r7_8 (r8_0 G r0_8))
                              · rcases e30 G with r3_6|b3_6
                                · rcases e14 G with r1_6|b1_6
                                  · exact Or.inl (fast9 40859292705 0 1 6 2 3 5 4 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_7 r7_8 (r8_0 G r0_8))
                                  · exact Or.inr (fast10 113903662661665 0 1 6 7 5 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                · exact Or.inr (fast10 5722916035105 0 1 9 8 10 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e34 G with r3_10|b3_10
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 129783224620065 0 1 6 2 3 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_0 G r0_8))
                                · exact Or.inr (fast10 132668375498785 0 1 6 7 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 589338918945 0 1 7 3 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 9003668511265 0 1 9 6 7 4 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 5722910136865 0 1 9 8 10 4 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_4 G b4_10) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e51 G with r6_11|b6_11
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 141108889002240 2 3 5 4 9 8 7 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_6 G r6_11) (r6_2 G r2_6))
                          · rcases e37 G with r4_7|b4_7
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 141245791084800 2 3 5 4 7 8 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 r7_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_2 G r2_6))
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 167127730762785 0 1 3 2 6 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                · rcases e10 G with r1_2|b1_2
                                  · exact Or.inl (fast9 131943916450320 1 2 3 5 4 6 11 10 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7))
                                  · rcases e28 G with r3_4|b3_4
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 95212783472640 3 5 4 6 11 10 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_3 G r3_9))
                                      · exact Or.inr (fast10 151019647812385 0 1 2 3 9 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 186332867805985 0 1 2 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 167497083064320 3 5 4 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_3 G r3_11))
                              · exact Or.inr (fast10 150883618127905 0 1 9 6 7 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                        · rcases e20 G with r2_4|b2_4
                          · rcases e9 G with r0_11|b0_11
                            · exact Or.inl (fast9 167127747474465 0 1 3 2 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e53 G with r7_9|b7_9
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 582310241040 1 3 2 6 4 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_1 G r1_7))
                                · rcases e37 G with r4_7|b4_7
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 435822281505 0 1 2 3 8 9 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) r4_6 (r6_0 G r0_6))
                                      · rcases e13 G with r1_5|b1_5
                                        · exact Or.inl (fast9 362515280400 1 2 3 8 9 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
                                        · rcases e25 G with r2_9|b2_9
                                          · exact Or.inl (fast9 225895207440 1 2 9 8 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_1 G r1_7))
                                          · rcases e28 G with r3_4|b3_4
                                            · rcases e23 G with r2_7|b2_7
                                              · rcases e30 G with r3_6|b3_6
                                                · rcases e59 G with r9_11|b9_11
                                                  · exact Or.inl (fast9 111567194591760 1 2 6 7 10 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 r2_6 (r6_7 G) r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_1 G r1_3))
                                                  · rcases e5 G with r0_7|b0_7
                                                    · exact Or.inl (fast9 582242034465 0 1 2 4 5 3 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                    · exact Or.inr (fast10 148806275563585 0 4 5 1 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 169685705324065 0 1 5 8 9 2 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                                              · exact Or.inr (fast10 169687584343585 0 1 5 8 9 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                                            · exact Or.inr (fast10 186332864599585 0 1 5 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                    · rcases e28 G with r3_4|b3_4
                                      · rcases e34 G with r3_10|b3_10
                                        · rcases e59 G with r9_11|b9_11
                                          · exact Or.inl (fast9 94847793373440 2 3 8 9 11 10 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) r4_6 (r6_2 G r2_6))
                                          · rcases e30 G with r3_6|b3_6
                                            · rcases e33 G with r3_9|b3_9
                                              · rcases e57 G with r8_11|b8_11
                                                · exact Or.inl (fast9 94783368864000 2 3 9 8 11 10 7 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) r4_6 (r6_2 G r2_6))
                                                · rcases e4 G with r0_6|b0_6
                                                  · exact Or.inl (fast9 361734104865 0 1 7 8 9 3 2 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 r4_6 (r6_0 G r0_6))
                                                  · rcases e1 G with r0_3|b0_3
                                                    · rcases e13 G with r1_5|b1_5
                                                      · exact Or.inl (fast9 36342895905 0 1 5 4 2 6 7 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_8 (r8_3 G r3_8) (r3_0 G r0_3))
                                                      · rcases e23 G with r2_7|b2_7
                                                        · rcases e16 G with r1_8|b1_8
                                                          · exact Or.inl (fast9 14051415585 0 1 8 7 6 2 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) r2_4 (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                                                          · rcases e43 G with r5_7|b5_7
                                                            · rcases e19 G with r1_11|b1_11
                                                              · exact Or.inl (fast9 52777754990625 0 1 11 7 5 4 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                                                              · rcases e5 G with r0_7|b0_7
                                                                · rcases e18 G with r1_10|b1_10
                                                                  · exact Or.inl (fast9 3301060330785 0 1 10 3 2 6 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_3 G r3_10) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_0 G r0_7))
                                                                  · rcases e50 G with r6_10|b6_10
                                                                    · exact Or.inl (fast9 148436586673185 0 1 3 2 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                                                    · rcases e24 G with r2_8|b2_8
                                                                      · exact Or.inl (fast9 582241039905 0 1 3 5 4 2 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                                                      · rcases e49 G with r6_9|b6_9
                                                                        · exact Or.inl (fast9 517912998945 0 1 3 2 4 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                                                        · exact Or.inr (fast10 148794957759265 0 1 2 8 9 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_8 (b8_9 G) (b9_6 G b6_9) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                                · exact Or.inr (fast10 148870700073025 0 4 5 1 8 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                                            · exact Or.inr (fast10 111340712230945 0 1 8 9 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                                                        · exact Or.inr (fast10 106134104572705 0 1 2 7 6 11 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_11 (b11_8 G b8_11) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                                                    · exact Or.inr (fast10 148803447038785 0 3 2 1 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) (b2_1 G b1_2) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                              · exact Or.inr (fast10 148803447046945 0 1 2 3 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 106068606337825 0 1 2 3 6 11 9 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 186178245658465 0 4 5 8 9 1 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) (b9_1 G b1_9) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186397292315425 0 1 2 3 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 150883933683745 0 1 9 5 4 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                              · rcases e16 G with r1_8|b1_8
                                · rcases e12 G with r1_4|b1_4
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 123735407600400 1 3 2 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 150635076134160 1 3 5 4 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                                      · exact Or.inr (fast10 144398538637345 0 1 10 8 9 7 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 151021372506145 0 1 4 5 9 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                · exact Or.inr (fast10 132230611075105 0 1 8 9 7 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e30 G with r3_6|b3_6
                              · rcases e43 G with r5_7|b5_7
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e53 G with r7_9|b7_9
                                    · rcases e40 G with r4_10|b4_10
                                      · exact Or.inl (fast9 148436569961505 0 1 3 2 6 4 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_4 G r4_6) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 582341701665 0 1 3 5 4 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 113473128827425 0 1 9 8 6 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                    · exact Or.inr (fast10 113457022700065 0 1 9 7 6 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 148806276678145 0 2 4 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 111276287721505 0 1 9 8 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 169531087877665 0 1 9 5 4 2 3 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 169532966897185 0 1 9 5 4 2 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_7 (b7_6 G) b6_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e49 G with r6_9|b6_9
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 92949117603840 3 5 4 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8))
                            · rcases e9 G with r0_11|b0_11
                              · exact Or.inl (fast9 158774287414305 0 1 3 2 6 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_0 G r0_11))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 151004408647680 3 5 4 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_3 G r3_10))
                                · rcases e12 G with r1_4|b1_4
                                  · exact Or.inl (fast9 517915952400 1 4 5 3 2 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7))
                                  · exact Or.inr (fast10 93020408459905 0 2 3 10 11 5 4 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_1 G b1_4) b1_9 (b9_8 G) (b8_0 G b0_8))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e12 G with r1_4|b1_4
                              · rcases e34 G with r3_10|b3_10
                                · rcases e20 G with r2_4|b2_4
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 74038660112400 1 3 10 11 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_1 G r1_4))
                                    · rcases e9 G with r0_11|b0_11
                                      · exact Or.inl (fast9 158331943859745 0 1 3 5 4 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                      · rcases e33 G with r3_9|b3_9
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 225894082320 1 3 9 8 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) (r7_1 G r1_7))
                                          · rcases e14 G with r1_6|b1_6
                                            · rcases e57 G with r8_11|b8_11
                                              · exact Or.inl (fast9 123516968125200 1 4 2 3 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6))
                                              · exact Or.inr (fast10 129984309624865 0 1 9 6 7 10 11 8 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_5 G b5_8) (b5_4 G) (b4_0 G b0_4))
                                            · exact Or.inr (fast10 146742986801185 0 1 6 7 10 8 9 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                        · exact Or.inr (fast10 148710652260865 0 2 3 9 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 129949948774945 0 1 9 6 7 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e59 G with r9_11|b9_11
                                      · exact Or.inl (fast9 141246714946320 1 3 2 5 4 8 9 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_1 G r1_7))
                                      · rcases e9 G with r0_11|b0_11
                                        · exact Or.inl (fast9 158331944973345 0 1 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                        · rcases e18 G with r1_10|b1_10
                                          · exact Or.inl (fast9 150635077247760 1 3 2 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                                          · rcases e16 G with r1_8|b1_8
                                            · rcases e25 G with r2_9|b2_9
                                              · exact Or.inl (fast9 436345251600 1 3 5 4 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_1 G r1_7))
                                              · rcases e4 G with r0_6|b0_6
                                                · exact Or.inl (fast9 32368899105 0 1 3 2 5 4 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                                · rcases e37 G with r4_7|b4_7
                                                  · rcases e57 G with r8_11|b8_11
                                                    · exact Or.inl (fast9 140778127303440 1 3 2 5 4 6 7 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_1 G r1_8))
                                                    · exact Or.inr (fast10 144478414980385 0 1 10 3 2 9 8 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                                  · exact Or.inr (fast10 6805819773985 0 1 9 2 3 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                            · exact Or.inr (fast10 148723537149985 0 1 8 9 6 7 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 129992898445345 0 1 9 6 7 10 11 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_0 G b0_8))
                                  · exact Or.inr (fast10 6804647606305 0 1 9 6 7 10 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 95221442609185 0 1 4 5 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                            · exact Or.inr (fast10 6804645386785 0 1 9 6 7 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 94766175918625 0 1 9 5 11 10 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                · rcases e49 G with r6_9|b6_9
                  · rcases e37 G with r4_7|b4_7
                    · rcases e51 G with r6_11|b6_11
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 57756187173120 2 3 11 10 4 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 150922819150080 2 3 8 9 6 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) r4_7 r7_11 (r11_10 G) (r10_2 G r2_10))
                          · rcases e30 G with r3_6|b3_6
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 105555089175585 0 1 3 2 6 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 167560752599040 3 5 4 7 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_3 G r3_11))
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 106134433440000 2 3 5 4 7 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_2 G r2_6))
                                  · exact Or.inr (fast10 146961776115745 0 1 7 6 10 4 5 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 8384658560545 0 1 7 6 3 2 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 95138703081505 0 1 7 6 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 158774290817280 2 3 5 4 6 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_2 G r2_11))
                      · exact Or.inr (fast10 167568959867425 0 1 7 4 5 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                  · exact Or.inr (fast10 148804319445025 0 1 7 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
        · rcases e49 G with r6_9|b6_9
          · rcases e46 G with r5_10|b5_10
            · exact Or.inl (fast9 57763675115520 3 7 11 10 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_3 G r3_8))
            · rcases e20 G with r2_4|b2_4
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 150635076134160 1 3 5 4 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_5 (r5_4 G) (r4_2 G r2_4) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
                · rcases e4 G with r0_6|b0_6
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 129744670897185 0 1 3 2 4 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e26 G with r2_10|b2_10
                        · exact Or.inl (fast9 75866462172705 0 1 3 11 10 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                        · rcases e37 G with r4_7|b4_7
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 131943157281825 0 1 3 2 4 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                            · exact Or.inr (fast10 148658860982305 0 1 9 8 7 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 150857781217825 0 1 9 8 7 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                      · exact Or.inr (fast10 150857882140705 0 1 9 8 7 6 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                  · exact Or.inr (fast10 76384285360225 0 4 5 11 10 1 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_1 G b1_10) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
              · rcases e50 G with r6_10|b6_10
                · rcases e15 G with r1_7|b1_7
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 94559201144865 0 1 3 7 11 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e6 G with r0_8|b0_8
                        · exact Or.inl (fast9 95147601702945 0 1 3 7 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 113251191370785 0 1 3 2 7 11 10 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_0 G r0_6))
                            · rcases e30 G with r3_6|b3_6
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 113869649359905 0 1 3 2 7 11 10 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_0 G r0_9))
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 75867266506785 0 1 7 11 10 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                  · rcases e19 G with r1_11|b1_11
                                    · exact Or.inl (fast9 52777790760225 0 1 11 7 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast10 62298505180705 0 1 11 5 4 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 224792246305 0 1 9 8 7 6 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 169549480003105 0 1 9 8 7 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_2 G b2_7) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 95075984146945 0 2 4 5 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                  · exact Or.inr (fast10 130103963617825 0 1 7 8 9 10 11 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                · exact Or.inr (fast10 7921371515425 0 1 9 8 7 6 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
          · exact Or.inr (fast10 148667417362465 0 1 9 6 7 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
    · rcases e18 G with r1_10|b1_10
      · rcases e3 G with r0_5|b0_5
        · exact Or.inl (fast9 73667406485025 0 1 10 11 3 2 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
        · rcases e37 G with r4_7|b4_7
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 150635077251600 1 2 3 5 4 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_10 G) (r10_1 G r1_10))
            · exact Or.inr (fast10 148867871556385 0 1 2 3 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
          · rcases e4 G with r0_6|b0_6
            · exact Or.inl (fast9 73668780122145 0 1 10 11 7 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
            · exact Or.inr (fast10 111276604260385 0 1 9 8 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 148794857108065 0 2 3 8 9 1 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_8 (b8_9 G) (b9_1 G b1_9) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
  · exact Or.inr (fast10 148803447042625 0 2 3 1 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))

theorem b910_591 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (b5_11 : G.blue 5 11) (b2_6 : G.blue 2 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · rcases e43 G with r5_7|b5_7
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 150634508808225 0 1 4 6 7 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e52 G with r7_8|b7_8
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 106207834755105 0 1 4 5 3 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e20 G with r2_4|b2_4
            · rcases e6 G with r0_8|b0_8
              · rcases e59 G with r9_11|b9_11
                · exact Or.inl (fast9 123735323661345 0 1 4 2 3 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 106142873382945 0 1 4 5 7 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 589757114145 0 1 4 5 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 73708081731105 0 1 10 11 3 2 4 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_7 r7_8 (r8_0 G r0_8))
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 40926139425 0 1 4 2 3 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 590296077345 0 1 4 2 3 5 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 74219019868705 0 1 10 11 5 6 7 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) b7_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                    · exact Or.inr (fast10 92567440394785 0 1 9 10 11 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
              · rcases e37 G with r4_7|b4_7
                · rcases e18 G with r1_10|b1_10
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 73669578020385 0 1 10 11 3 2 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 73669436462625 0 1 10 11 3 2 4 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 r4_7 (r7_5 G r5_7) (r5_0 G r0_5))
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 151004339389200 1 4 2 3 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_2 G r2_4) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_1 G r1_10))
                        · rcases e5 G with r0_7|b0_7
                          · exact Or.inl (fast9 73669703849505 0 1 10 11 3 2 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_0 G r0_7))
                          · exact Or.inr (fast10 57611233818625 0 5 11 10 8 9 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e50 G with r6_10|b6_10
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 111705455796480 2 3 4 6 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_2 G r2_9))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 167127495693345 0 1 4 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e38 G with r4_8|b4_8
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 111566943494400 2 3 7 6 10 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                              · rcases e49 G with r6_9|b6_9
                                · exact Or.inl (fast9 76382604960000 2 3 7 11 10 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 131943157281825 0 1 3 2 4 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 57756120326160 1 3 11 10 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_1 G r1_4))
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 148436586673185 0 1 3 2 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                        · exact Or.inr (fast10 74151156385825 0 1 10 11 5 4 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_2 G b2_9) b2_6 (b6_7 G) (b7_0 G b0_7))
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 57756120326400 2 3 11 10 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                                    · exact Or.inr (fast10 169737200284705 0 1 3 2 6 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e5 G with r0_7|b0_7
                              · exact Or.inl (fast9 113252248015905 0 1 4 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_0 G r0_7))
                              · exact Or.inr (fast10 169694753915905 0 7 6 2 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e39 G with r4_9|b4_9
                        · rcases e46 G with r5_10|b5_10
                          · exact Or.inl (fast9 92940411674880 2 3 5 10 11 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 151004342657280 2 3 5 4 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10))
                            · rcases e42 G with r5_6|b5_6
                              · rcases e9 G with r0_11|b0_11
                                · exact Or.inl (fast9 158331945833505 0 1 4 2 3 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 444538893345 0 1 3 2 4 9 8 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_0 G r0_5))
                                    · rcases e4 G with r0_6|b0_6
                                      · exact Or.inl (fast9 444680451105 0 1 3 2 4 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 581519880225 0 1 3 5 6 7 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                        · rcases e32 G with r3_8|b3_8
                                          · rcases e24 G with r2_8|b2_8
                                            · exact Or.inl (fast9 53366133039360 2 3 11 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8))
                                            · exact Or.inr (fast10 148657518806305 0 1 9 8 2 6 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) b2_6 b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                                          · exact Or.inr (fast10 9019558876705 0 1 9 8 3 2 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 b6_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 53357543235840 2 3 11 7 6 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_4 G r4_9) (r4_2 G r2_4))
                                      · exact Or.inr (fast10 130468313838625 0 1 3 2 6 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 7323011003425 0 1 3 2 6 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
                              · rcases e1 G with r0_3|b0_3
                                · rcases e33 G with r3_9|b3_9
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 141027136868385 0 1 8 9 4 5 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                    · rcases e15 G with r1_7|b1_7
                                      · rcases e57 G with r8_11|b8_11
                                        · exact Or.inl (fast9 106134283456545 0 1 4 5 7 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                        · rcases e40 G with r4_10|b4_10
                                          · exact Or.inl (fast9 92940408164385 0 1 4 10 11 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 94781498133025 0 1 9 8 11 10 4 5 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 (b6_2 G b2_6) (b2_0 G b0_2))
                                      · rcases e21 G with r2_5|b2_5
                                        · exact Or.inl (fast9 297970931745 0 1 4 9 8 7 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 132668123514145 0 1 7 6 2 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 74328809965345 0 1 10 11 5 6 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 111274154305825 0 1 9 8 10 11 5 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e54 G with r7_10|b7_10
                            · rcases e32 G with r3_8|b3_8
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 141245641101345 0 1 4 5 7 8 9 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 508152748065 0 1 4 5 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                  · rcases e15 G with r1_7|b1_7
                                    · rcases e45 G with r5_9|b5_9
                                      · exact Or.inl (fast9 141108739018785 0 1 4 5 9 8 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                      · rcases e49 G with r6_9|b6_9
                                        · exact Or.inl (fast9 516843343905 0 1 4 5 7 6 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                        · rcases e10 G with r1_2|b1_2
                                          · exact Or.inl (fast9 148435685905185 0 1 2 4 5 7 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                          · exact Or.inr (fast10 111712174342945 0 1 2 6 10 11 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 b6_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 169737988801825 0 1 7 6 2 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 113490221373985 0 1 9 4 5 11 10 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 113458160077345 0 1 9 4 5 11 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                          · exact Or.inr (fast10 113455995857185 0 1 9 4 5 11 10 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 111274020608545 0 1 9 8 10 11 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 92567440394785 0 1 9 10 11 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
            · rcases e4 G with r0_6|b0_6
              · rcases e11 G with r1_3|b1_3
                · rcases e5 G with r0_7|b0_7
                  · rcases e25 G with r2_9|b2_9
                    · exact Or.inl (fast9 517816407585 0 1 4 5 3 2 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 148436590866465 0 1 3 5 4 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                      · rcases e48 G with r6_8|b6_8
                        · rcases e53 G with r7_9|b7_9
                          · exact Or.inl (fast9 582341701665 0 1 3 5 4 6 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                          · exact Or.inr (fast10 169532115584545 0 1 9 7 6 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 169548221711905 0 1 9 8 6 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 92567977265185 0 1 9 10 11 5 4 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 132667251438625 0 1 3 2 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 111274188343585 0 1 9 8 10 11 5 4 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_0 G b0_6))
        · rcases e1 G with r0_3|b0_3
          · rcases e39 G with r4_9|b4_9
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 141027136868385 0 1 8 9 4 5 7 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 r7_11 (r11_3 G r3_11) (r3_0 G r0_3))
              · rcases e20 G with r2_4|b2_4
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 73668628027425 0 1 10 11 7 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_0 G r0_3))
                  · rcases e21 G with r2_5|b2_5
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 298341077025 0 1 4 9 8 6 7 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_0 G r0_3))
                      · rcases e28 G with r3_4|b3_4
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 129744523990305 0 1 4 5 2 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e6 G with r0_8|b0_8
                              · exact Or.inl (fast9 589858022145 0 3 2 5 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_0 G r0_8))
                              · rcases e37 G with r4_7|b4_7
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 105851491918080 2 3 4 9 8 11 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_2 G r2_5))
                                  · rcases e38 G with r4_8|b4_8
                                    · rcases e7 G with r0_9|b0_9
                                      · exact Or.inl (fast9 654534189825 0 3 2 5 6 7 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_5 r5_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_0 G r0_9))
                                      · rcases e33 G with r3_9|b3_9
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 148435485560865 0 1 4 6 7 5 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                          · rcases e13 G with r1_5|b1_5
                                            · exact Or.inl (fast9 581233446945 0 1 5 6 7 4 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_4 G r4_7) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 76594419861025 0 1 5 11 10 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 169567288575265 0 1 9 3 2 6 7 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 73699647949345 0 1 10 11 5 4 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                                · exact Or.inr (fast10 150647394929185 0 1 8 6 7 4 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                            · exact Or.inr (fast10 150857881487905 0 1 9 8 7 6 5 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) b5_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                        · exact Or.inr (fast10 169337751561505 0 1 8 6 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169549580207905 0 1 9 8 7 6 2 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_5 b5_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169338842056225 0 1 8 7 6 2 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169759715295745 0 2 6 7 8 9 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
          · rcases e59 G with r9_11|b9_11
            · rcases e38 G with r4_8|b4_8
              · rcases e13 G with r1_5|b1_5
                · rcases e20 G with r2_4|b2_4
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 123735323661345 0 1 4 2 3 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 73669299228705 0 1 10 11 3 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                        · rcases e42 G with r5_6|b5_6
                          · exact Or.inl (fast9 105554529318945 0 1 5 6 7 11 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_0 G r0_4))
                          · exact Or.inr (fast10 111274154305825 0 1 9 8 10 11 5 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                      · exact Or.inr (fast10 148868995613185 0 2 6 7 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 111274020612385 0 1 9 8 10 11 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 75894088575265 0 1 5 11 10 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 169351978623745 0 3 2 6 7 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 76100243859745 0 1 9 11 10 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
    · exact Or.inr (fast10 111276318525985 0 1 9 8 10 11 5 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
  · rcases e52 G with r7_8|b7_8
    · rcases e49 G with r6_9|b6_9
      · rcases e54 G with r7_10|b7_10
        · exact Or.inl (fast9 167497083064320 3 5 4 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_3 G r3_11))
        · rcases e24 G with r2_8|b2_8
          · rcases e44 G with r5_8|b5_8
            · rcases e33 G with r3_9|b3_9
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 92949118460160 2 3 5 10 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8))
                · rcases e37 G with r4_7|b4_7
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 129783261569280 2 3 5 4 6 10 11 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_2 G r2_8))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 31762716705 0 1 5 4 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 53228696183040 2 3 11 7 6 9 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_4 G r4_9) (r4_5 G) r5_8 (r8_2 G r2_8))
                          · exact Or.inr (fast10 8068250470945 0 1 5 4 9 8 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                      · exact Or.inr (fast10 94560017688865 0 1 4 5 11 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 5723201669665 0 1 9 8 10 5 4 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
              · exact Or.inr (fast10 95137825004065 0 1 4 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 8132675963425 0 1 4 5 8 9 10 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
          · exact Or.inr (fast10 76593883121680 1 4 5 11 10 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_2 G b2_6) b2_8 (b8_9 G) (b9_1 G b1_9))
      · exact Or.inr (fast10 95137975962145 0 1 4 5 11 10 8 9 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_2 G b2_6) (b2_0 G b0_2))
    · exact Or.inr (fast10 94590367631905 0 1 4 5 11 10 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))

theorem b910_592 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b3_7 : G.blue 3 7) (r6_11 : G.red 6 11) (r5_7 : G.red 5 7) (r1_2 : G.red 1 2) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · exact Or.inl (fast9 150633216099105 0 1 2 3 5 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_10 G) (r10_0 G r0_10))
  · rcases e2 G with r0_4|b0_4
    · exact Or.inl (fast9 87962918929185 0 1 2 3 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
    · rcases e48 G with r6_8|b6_8
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 652958122785 0 1 2 3 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 53430589989120 2 3 11 7 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_2 G r2_9))
          · rcases e50 G with r6_10|b6_10
            · rcases e47 G with r5_11|b5_11
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 105593789498145 0 1 2 3 5 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 140740027368225 0 1 2 3 5 4 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_7 G r7_11) (r7_0 G r0_7))
                  · rcases e41 G with r4_11|b4_11
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 123147606442785 0 1 2 3 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 105593788772880 1 2 3 5 4 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_1 G r1_8))
                        · rcases e19 G with r1_11|b1_11
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 158909600182800 1 2 3 5 4 6 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_1 G r1_11))
                            · exact Or.inr (fast10 92786762221345 0 1 8 10 11 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 57610980067105 0 1 11 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 131943162200865 0 1 2 3 5 7 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                      · exact Or.inr (fast10 57610980198145 0 4 11 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e37 G with r4_7|b4_7
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 140739524051745 0 1 2 3 5 4 7 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_6 G r6_11) (r6_0 G r0_6))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 113289832177920 2 3 5 4 7 11 10 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_2 G r2_8))
                    · exact Or.inr (fast10 75894659122945 0 4 5 11 10 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 169532568589345 0 1 9 2 3 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
            · rcases e45 G with r5_9|b5_9
              · rcases e41 G with r4_11|b4_11
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 123184096887585 0 1 2 3 5 4 11 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) r6_8 (r8_0 G r0_8))
                  · rcases e19 G with r1_11|b1_11
                    · exact Or.inl (fast9 158701310718480 1 2 3 5 9 8 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_1 G r1_11))
                    · exact Or.inr (fast10 57837724137505 0 1 11 10 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                · exact Or.inr (fast10 167333654582305 0 1 9 2 3 7 6 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
              · exact Or.inr (fast10 7178058084865 0 2 3 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
      · rcases e59 G with r9_11|b9_11
        · rcases e21 G with r2_5|b2_5
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 123735328703265 0 1 2 3 5 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 123733818028560 1 2 3 5 4 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 141356086739745 0 1 2 3 5 4 6 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_9 G r9_11) (r9_0 G r0_9))
                · rcases e46 G with r5_10|b5_10
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 129744675816225 0 1 2 3 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e20 G with r2_4|b2_4
                      · rcases e5 G with r0_7|b0_7
                        · exact Or.inl (fast9 140740027368225 0 1 2 3 5 4 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_7 G r7_11) (r7_0 G r0_7))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 123735410745600 2 3 5 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                          · rcases e19 G with r1_11|b1_11
                            · rcases e45 G with r5_9|b5_9
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 158701059060240 1 2 3 5 9 8 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_1 G r1_11))
                                · rcases e32 G with r3_8|b3_8
                                  · exact Or.inl (fast9 158690592633360 1 2 3 8 9 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_6 r6_11 (r11_1 G r1_11))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 106069673713920 2 3 5 7 6 11 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                                    · rcases e47 G with r5_11|b5_11
                                      · rcases e1 G with r0_3|b0_3
                                        · exact Or.inl (fast9 140739221951265 0 1 2 4 5 7 6 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                        · rcases e3 G with r0_5|b0_5
                                          · exact Or.inl (fast9 87962668253985 0 1 2 3 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_0 G r0_5))
                                          · rcases e12 G with r1_4|b1_4
                                            · exact Or.inl (fast9 111052692468240 1 2 3 5 10 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_1 G r1_4))
                                            · exact Or.inr (fast10 507974857345 0 2 3 7 6 8 9 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9) b1_4 (b4_5 G) (b5_0 G b0_5))
                                      · exact Or.inr (fast10 169351726969345 0 2 3 7 6 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 167127500993040 1 2 3 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_1 G r1_11))
                                  · exact Or.inr (fast10 243358066465 0 1 9 5 4 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 7178058084865 0 2 3 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 169832754459265 0 2 3 7 6 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9) b1_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e40 G with r4_10|b4_10
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 75868577083920 1 2 3 11 10 4 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_6 (r6_7 G) (r7_5 G r5_7) (r5_1 G r1_5))
                          · exact Or.inr (fast10 727866172705 0 1 5 4 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 11220149696545 0 1 9 8 6 7 3 2 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_10 (b10_0 G b0_10))
                  · rcases e26 G with r2_10|b2_10
                    · rcases e28 G with r3_4|b3_4
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 151115576582400 2 3 4 5 7 6 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_7 (r7_6 G) r6_9 r9_11 (r11_10 G) (r10_2 G r2_10))
                        · exact Or.inr (fast10 9239642386945 0 2 3 7 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 11220159066145 0 1 9 8 6 7 3 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 8810397329185 0 1 8 6 7 3 2 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 225042921505 0 1 9 8 6 7 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 76100495514145 0 1 9 11 10 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))

theorem b910_593 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b3_7 : G.blue 3 7) (r6_11 : G.red 6 11) (r5_7 : G.red 5 7) (b1_2 : G.blue 1 2) (r6_9 : G.red 6 9) (b2_8 : G.blue 2 8) (r0_11 : G.red 0 11) (_b1_8 : G.blue 1 8) (r0_8 : G.red 0 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · exact Or.inl (fast9 106141648637985 0 1 4 5 3 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
  · rcases e25 G with r2_9|b2_9
    · exact Or.inl (fast9 158544563753985 0 8 9 2 3 5 4 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_0 G r0_11))
    · rcases e50 G with r6_10|b6_10
      · rcases e13 G with r1_5|b1_5
        · exact Or.inl (fast9 88551071957025 0 1 5 3 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
        · rcases e41 G with r4_11|b4_11
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 106141648760865 0 1 3 5 4 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
            · rcases e2 G with r0_4|b0_4
              · exact Or.inl (fast9 88551072088065 0 4 5 3 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
              · rcases e54 G with r7_10|b7_10
                · exact Or.inl (fast9 167342468562945 0 8 9 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e45 G with r5_9|b5_9
                  · rcases e42 G with r5_6|b5_6
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 91847950467105 0 1 10 6 11 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) r6_11 (r11_4 G r4_11) (r4_5 G) r5_9 (r9_8 G) (r8_0 G r0_8))
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 106142454054945 0 1 7 5 4 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e19 G with r1_11|b1_11
                            · exact Or.inl (fast9 53365091745825 0 1 11 3 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 167342249345025 0 8 9 4 5 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 8068099512865 0 1 5 4 9 8 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 148803447043105 0 1 3 2 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
                    · exact Or.inr (fast10 6895445869345 0 1 2 9 8 10 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 7178242638625 0 1 2 3 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
          · rcases e53 G with r7_9|b7_9
            · exact Or.inl (fast9 167341712605185 0 8 9 7 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
            · exact Or.inr (fast10 76375256177185 0 1 4 11 10 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · rcases e46 G with r5_10|b5_10
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 167342217887745 0 8 9 4 6 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_0 G r0_11))
          · exact Or.inr (fast10 6895687670305 0 1 4 9 8 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 5125593790480 1 4 5 10 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9))

theorem b910_594 (_b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b3_7 : G.blue 3 7) (r6_11 : G.red 6 11) (r5_7 : G.red 5 7) (b1_2 : G.blue 1 2) (r6_9 : G.red 6 9) (_b2_8 : G.blue 2 8) (r0_11 : G.red 0 11) (b1_8 : G.blue 1 8) (b0_8 : G.blue 0 8) (r6_10 : G.red 6 10) (r1_4 : G.red 1 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · exact Or.inl (fast9 106173609234465 0 1 4 5 3 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
  · rcases e25 G with r2_9|b2_9
    · exact Or.inl (fast9 158810849367585 0 1 4 5 3 2 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) r6_11 (r11_0 G r0_11))
    · rcases e26 G with r2_10|b2_10
      · exact Or.inl (fast9 166026394424865 0 1 4 5 3 2 10 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_6 G r6_10) r6_11 (r11_0 G r0_11))
      · rcases e4 G with r0_6|b0_6
        · rcases e23 G with r2_7|b2_7
          · exact Or.inl (fast9 158331692078625 0 1 4 5 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 158836619169825 0 1 4 5 3 8 9 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_0 G r0_11))
            · rcases e42 G with r5_6|b5_6
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 158331945833505 0 1 4 2 3 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e59 G with r9_11|b9_11
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 158765735411745 0 1 4 5 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 113252000550945 0 1 4 5 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 158331943736865 0 1 4 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e47 G with r5_11|b5_11
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 92361282773025 0 1 4 10 11 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 7324270281505 0 1 2 3 7 10 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_4 G b4_10) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 130469572133665 0 1 2 3 7 10 11 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 129786673906465 0 1 2 3 7 10 11 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_8 (b8_0 G b0_8))
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 113252000550945 0 1 4 5 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 158331943736865 0 1 4 5 3 2 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 167827826820385 0 1 8 3 2 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
              · rcases e38 G with r4_8|b4_8
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 92361282773025 0 1 4 10 11 3 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) r3_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                  · exact Or.inr (fast10 9940005045025 0 1 2 3 7 6 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_0 G b0_8))
                · exact Or.inr (fast10 727300195105 0 1 2 3 7 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_0 G b0_9))
        · rcases e38 G with r4_8|b4_8
          · rcases e59 G with r9_11|b9_11
            · rcases e19 G with r1_11|b1_11
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 158331692078625 0 1 4 5 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 141219971960865 0 1 4 5 7 6 9 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_9 r9_11 (r11_3 G r3_11) (r3_0 G r0_3))
                  · rcases e13 G with r1_5|b1_5
                    · exact Or.inl (fast9 158765734428705 0 1 5 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e20 G with r2_4|b2_4
                      · exact Or.inl (fast9 158331694175265 0 1 4 2 3 5 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 726696084865 0 6 7 3 2 4 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) (b5_1 G b1_5) b1_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 57610980067105 0 1 11 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 94848346523425 0 1 8 9 11 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
          · rcases e27 G with r2_11|b2_11
            · exact Or.inl (fast9 158331090204705 0 1 4 6 7 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
            · exact Or.inr (fast10 111276596430625 0 1 9 8 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_595 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b3_7 : G.blue 3 7) (r6_11 : G.red 6 11) (r5_7 : G.red 5 7) (b1_2 : G.blue 1 2) (r6_9 : G.red 6 9) (b2_8 : G.blue 2 8) (r0_11 : G.red 0 11) (_b1_8 : G.blue 1 8) (b0_8 : G.blue 0 8) (r6_10 : G.red 6 10) (b1_4 : G.blue 1 4) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · rcases e13 G with r1_5|b1_5
    · exact Or.inl (fast9 158744259347745 0 1 5 3 2 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
    · rcases e41 G with r4_11|b4_11
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 88615496720640 2 3 5 4 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9))
        · rcases e40 G with r4_10|b4_10
          · exact Or.inl (fast9 111671166378240 2 3 5 4 10 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_9 (r9_2 G r2_9))
          · exact Or.inr (fast10 5525596314145 0 1 5 4 10 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · rcases e48 G with r6_8|b6_8
        · exact Or.inl (fast9 95212029354240 2 3 5 7 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_7 r7_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_2 G r2_9))
        · exact Or.inr (fast10 75894337280545 0 1 4 11 10 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · rcases e42 G with r5_6|b5_6
    · rcases e54 G with r7_10|b7_10
      · rcases e32 G with r3_8|b3_8
        · exact Or.inl (fast9 167342468567040 3 8 9 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_3 G r3_11))
        · rcases e4 G with r0_6|b0_6
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 167127751667745 0 1 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 167351024943105 0 6 9 8 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e14 G with r1_6|b1_6
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 158331877746465 0 1 6 4 5 3 2 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_0 G r0_11))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 167125823285025 0 1 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e37 G with r4_7|b4_7
                      · rcases e48 G with r6_8|b6_8
                        · rcases e7 G with r0_9|b0_9
                          · exact Or.inl (fast9 167278044053505 0 9 8 6 4 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e45 G with r5_9|b5_9
                            · exact Or.inl (fast9 158692656218145 0 1 6 8 9 5 4 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) r4_7 r7_11 (r11_0 G r0_11))
                            · rcases e59 G with r9_11|b9_11
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 158331878986785 0 1 6 2 3 5 4 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_7 r7_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 371670088225 0 1 4 5 9 8 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_2 G b2_6) (b2_0 G b0_2))
                              · exact Or.inr (fast10 111574669407265 0 1 3 2 10 11 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) b4_8 (b8_0 G b0_8))
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 167402580344865 0 1 6 9 5 4 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_5 G r5_9) (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                          · exact Or.inr (fast10 388849956385 0 1 4 5 9 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_0 G b0_8))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e22 G with r2_6|b2_6
                          · exact Or.inl (fast9 167127703114785 0 1 6 2 3 5 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                          · rcases e3 G with r0_5|b0_5
                            · rcases e57 G with r8_11|b8_11
                              · exact Or.inl (fast9 113548257656865 0 1 6 9 8 11 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_0 G r0_5))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e13 G with r1_5|b1_5
                                    · exact Or.inl (fast9 95178491707425 0 1 5 3 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_0 G r0_9))
                                    · exact Or.inr (fast10 167170062706465 0 1 5 4 7 3 2 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_7 (b7_3 G b3_7) (b3_2 G) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 149161076864545 0 1 3 7 6 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 167170067022625 0 1 2 3 7 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                            · exact Or.inr (fast10 516564792865 0 1 3 7 6 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_2 G b2_6) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 150677392605985 0 1 2 3 7 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                · rcases e27 G with r2_11|b2_11
                  · rcases e3 G with r0_5|b0_5
                    · rcases e18 G with r1_10|b1_10
                      · exact Or.inl (fast9 161628283041825 0 1 10 6 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
                      · rcases e37 G with r4_7|b4_7
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 140738450188065 0 1 7 4 5 3 2 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_0 G r0_6))
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 167497083060225 0 5 4 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e8 G with r0_10|b0_10
                              · exact Or.inl (fast9 150633937397505 0 6 7 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e47 G with r5_11|b5_11
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 111631722020865 0 5 4 7 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 169841310848545 0 1 6 7 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169351911523105 0 1 2 3 7 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_8 (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e45 G with r5_9|b5_9
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 167497083060225 0 5 4 6 9 8 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e57 G with r8_11|b8_11
                                · rcases e15 G with r1_7|b1_7
                                  · exact Or.inl (fast9 131942355850785 0 1 7 5 3 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 111630648095745 0 5 3 2 10 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                    · rcases e46 G with r5_10|b5_10
                                      · exact Or.inl (fast9 163244562981120 2 3 5 10 7 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_2 G r2_11))
                                      · exact Or.inr (fast10 7740664141345 0 1 6 7 3 2 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_8 (b8_0 G b0_8))
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 162728566421505 0 6 7 10 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 129777856256545 0 1 6 7 4 10 11 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 167170067022625 0 1 2 3 7 4 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                            · exact Or.inr (fast10 525119084065 0 1 6 7 3 2 9 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 150677392605985 0 1 2 3 7 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                    · exact Or.inr (fast10 516531246625 0 1 6 7 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                  · rcases e2 G with r0_4|b0_4
                    · rcases e58 G with r9_10|b9_10
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 167488527663105 0 4 5 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_0 G r0_11))
                        · exact Or.inr (fast10 111070441277200 1 4 5 8 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_1 G b1_6))
                      · exact Or.inr (fast10 132603944392225 0 1 6 7 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                    · exact Or.inr (fast10 131981174789665 0 1 6 7 3 2 11 10 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_0 G b0_4))
          · rcases e21 G with r2_5|b2_5
            · rcases e45 G with r5_9|b5_9
              · rcases e11 G with r1_3|b1_3
                · exact Or.inl (fast9 158331944973345 0 1 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 53357546184960 2 3 11 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 158774290817280 2 3 5 4 6 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_2 G r2_11))
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 161628283045665 0 1 10 6 4 5 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_0 G r0_11))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 167471347933440 2 3 5 4 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_6 G r6_9) (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11))
                          · rcases e13 G with r1_5|b1_5
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 164929012253985 0 1 5 3 2 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 6896006432545 0 1 4 9 8 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 436378830625 0 1 5 4 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 111070438197025 0 1 4 8 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 371955304225 0 1 4 5 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 444969747745 0 1 4 5 2 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) (b6_0 G b0_6))
      · rcases e47 G with r5_11|b5_11
        · rcases e45 G with r5_9|b5_9
          · rcases e20 G with r2_4|b2_4
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 105842898182400 2 3 8 9 5 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 70885586837760 2 3 5 11 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4))
                · rcases e4 G with r0_6|b0_6
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 158331945956385 0 1 3 2 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                    · rcases e46 G with r5_10|b5_10
                      · rcases e15 G with r1_7|b1_7
                        · exact Or.inl (fast9 140738449208865 0 1 7 5 4 2 3 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_0 G r0_6))
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 158331942880545 0 1 5 3 2 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 105851486019840 2 3 5 9 8 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                            · exact Or.inr (fast10 113273323428385 0 1 5 4 8 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 6160598136865 0 1 4 5 10 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 105851486019840 2 3 5 9 8 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                    · exact Or.inr (fast10 132175907279905 0 1 9 2 3 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
            · rcases e13 G with r1_5|b1_5
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 158765734182945 0 1 5 3 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 158765734428705 0 1 5 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_0 G r0_11))
                  · rcases e57 G with r8_11|b8_11
                    · rcases e4 G with r0_6|b0_6
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 167127498638625 0 1 5 3 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 164929012253985 0 1 5 3 2 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e14 G with r1_6|b1_6
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 123799835246625 0 1 5 4 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 158845174301985 0 1 5 3 2 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_6 r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                · rcases e21 G with r2_5|b2_5
                                  · exact Or.inl (fast9 106133091013665 0 1 5 2 3 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                  · exact Or.inr (fast10 9523825960225 0 1 4 5 2 3 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e46 G with r5_10|b5_10
                                · rcases e11 G with r1_3|b1_3
                                  · exact Or.inl (fast9 158845175672865 0 1 3 5 4 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                  · rcases e59 G with r9_11|b9_11
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 88405613494305 0 1 5 3 11 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e3 G with r0_5|b0_5
                                        · rcases e15 G with r1_7|b1_7
                                          · exact Or.inl (fast9 158845980966945 0 1 7 5 4 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                          · rcases e18 G with r1_10|b1_10
                                            · exact Or.inl (fast9 162143710543905 0 1 10 5 4 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                            · rcases e21 G with r2_5|b2_5
                                              · exact Or.inl (fast9 106133091013665 0 1 5 2 3 11 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                              · rcases e39 G with r4_9|b4_9
                                                · exact Or.inl (fast9 123516971384865 0 1 5 4 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                                · exact Or.inr (fast10 662556923425 0 1 6 7 3 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 516531246625 0 1 6 7 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 149097105544225 0 1 4 2 3 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 6160598136865 0 1 4 5 10 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                              · exact Or.inr (fast10 76529338120225 0 1 4 11 10 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e27 G with r2_11|b2_11
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 158331944973345 0 1 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 164342732685345 0 1 5 4 10 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                              · exact Or.inr (fast10 9168044373025 0 1 3 2 9 8 4 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) b4_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 131961159112225 0 1 4 8 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                        · exact Or.inr (fast10 8828745901345 0 1 4 5 2 3 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                    · rcases e21 G with r2_5|b2_5
                      · rcases e4 G with r0_6|b0_6
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 158774290808865 0 1 5 4 6 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_0 G r0_11))
                          · rcases e11 G with r1_3|b1_3
                            · exact Or.inl (fast9 158331944973345 0 1 3 2 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 106173607990305 0 1 5 2 3 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                              · exact Or.inr (fast10 149161530053665 0 1 4 2 3 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 131969749046305 0 1 4 2 3 8 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 167170600559905 0 1 4 5 2 3 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
              · rcases e57 G with r8_11|b8_11
                · rcases e4 G with r0_6|b0_6
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 158845175672865 0 1 3 5 4 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 158845915649025 0 6 7 2 3 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 151075561939200 2 3 5 4 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_10 G) (r10_2 G r2_10))
                          · rcases e15 G with r1_7|b1_7
                            · exact Or.inl (fast9 158845980966945 0 1 7 5 4 6 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                            · rcases e40 G with r4_10|b4_10
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 126446141202465 0 1 10 4 5 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · rcases e39 G with r4_9|b4_9
                                  · rcases e22 G with r2_6|b2_6
                                    · exact Or.inl (fast9 158845109682945 0 6 2 3 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 94783612784640 3 4 9 8 11 10 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5))
                                      · exact Or.inr (fast10 9940822677025 0 1 5 4 3 2 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 8068099512865 0 1 5 4 9 8 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 6160597153825 0 1 5 4 10 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 76529338120225 0 1 4 11 10 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 9241061754145 0 1 5 4 2 9 8 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) b2_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 167170599576865 0 1 5 4 2 3 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
          · exact Or.inr (fast10 8068100495905 0 1 4 5 9 8 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 94602833135905 0 1 4 5 11 10 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
    · exact Or.inr (fast10 663123884065 0 1 4 5 6 7 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))

theorem b910_596 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b3_7 : G.blue 3 7) (r6_11 : G.red 6 11) (r5_7 : G.red 5 7) (b1_2 : G.blue 1 2) (r6_9 : G.red 6 9) (b2_8 : G.blue 2 8) (b0_11 : G.blue 0 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e4 G with r0_6|b0_6
  · rcases e38 G with r4_8|b4_8
    · rcases e50 G with r6_10|b6_10
      · rcases e25 G with r2_9|b2_9
        · exact Or.inl (fast9 53430809207040 2 3 11 6 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9))
        · rcases e14 G with r1_6|b1_6
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 71021636309025 0 1 6 11 3 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 88000716890145 0 1 6 7 11 3 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_8 (r8_0 G r0_8))
              · rcases e37 G with r4_7|b4_7
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 73669584310305 0 1 10 11 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) r3_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 123160491221025 0 1 8 4 5 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e28 G with r3_4|b3_4
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150634223726625 0 1 6 7 4 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 111340711710720 3 4 8 9 10 11 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5))
                          · rcases e42 G with r5_6|b5_6
                            · rcases e26 G with r2_10|b2_10
                              · exact Or.inl (fast9 150995850174720 2 3 4 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10))
                              · rcases e48 G with r6_8|b6_8
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 148797363790080 2 3 4 8 9 6 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 r4_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7))
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 167496329072640 3 4 5 7 9 8 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_4 (r4_5 G) r5_7 r7_9 (r9_8 G) (r8_6 G r6_8) r6_10 (r10_11 G) (r11_3 G r3_11))
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 53220107362560 2 3 11 7 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 167496009584640 3 5 7 6 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_3 G r3_11))
                                        · exact Or.inr (fast10 186106577946145 0 1 8 9 7 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_2 G b2_7) b2_5 (b5_4 G) b4_10 (b10_11 G) (b11_0 G b0_11))
                                · exact Or.inr (fast10 186398728536865 0 1 2 3 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                            · rcases e40 G with r4_10|b4_10
                              · exact Or.inl (fast9 167496009584640 3 5 7 6 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_3 G r3_11))
                              · exact Or.inr (fast10 9940005045025 0 1 2 3 7 6 5 4 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_0 G b0_8))
                      · rcases e13 G with r1_5|b1_5
                        · rcases e45 G with r5_9|b5_9
                          · exact Or.inl (fast9 167350836203520 3 5 9 8 4 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11))
                          · exact Or.inr (fast10 186332867805985 0 1 2 3 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186332864599585 0 1 5 4 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e46 G with r5_10|b5_10
                  · rcases e47 G with r5_11|b5_11
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 123160491221025 0 1 8 4 5 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 167496009584640 3 5 7 6 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_3 G r3_11))
                        · exact Or.inr (fast10 186107107501345 0 1 8 9 2 3 7 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_4 G b4_7) b4_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 150677392605985 0 1 2 3 7 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact Or.inr (fast10 9523292422945 0 1 2 3 7 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 186333985265185 0 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
      · exact Or.inr (fast10 186042816685345 0 1 9 8 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
    · rcases e46 G with r5_10|b5_10
      · rcases e12 G with r1_4|b1_4
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 106141648637985 0 1 4 5 3 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e50 G with r6_10|b6_10
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 88551072088080 1 4 5 3 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_1 G r1_8))
              · rcases e7 G with r0_9|b0_9
                · exact Or.inl (fast9 106173609234465 0 1 4 5 3 11 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_0 G r0_9))
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 113252000550945 0 1 4 5 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 123147605206305 0 1 4 5 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 185832503014945 0 1 8 4 5 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186042816685345 0 1 9 8 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e54 G with r7_10|b7_10
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 57794563088640 2 3 11 10 7 5 4 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_6 r6_9 (r9_2 G r2_9))
            · rcases e11 G with r1_3|b1_3
              · exact Or.inl (fast9 75868071800865 0 1 3 11 10 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e42 G with r5_6|b5_6
                · rcases e45 G with r5_9|b5_9
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 123435368865825 0 1 8 9 5 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_5 G r5_9) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e48 G with r6_8|b6_8
                      · rcases e37 G with r4_7|b4_7
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 111640278405120 3 5 4 7 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_7 r7_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_3 G r3_8))
                          · rcases e18 G with r1_10|b1_10
                            · exact Or.inl (fast9 3815162314785 0 1 10 7 4 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                            · rcases e14 G with r1_6|b1_6
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 88550472179745 0 1 6 7 11 3 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_5 r5_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e3 G with r0_5|b0_5
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 131941455389985 0 1 6 4 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                    · rcases e50 G with r6_10|b6_10
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 131942528869665 0 1 6 7 2 3 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 111601563758625 0 1 6 7 10 11 3 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_5 G r5_9) (r5_0 G r0_5))
                                          · rcases e21 G with r2_5|b2_5
                                            · exact Or.inl (fast9 111051807946785 0 1 6 7 10 11 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 (r5_0 G r0_5))
                                            · exact Or.inr (fast10 186332865586465 0 1 4 5 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 186115831128865 0 1 2 9 8 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) (b8_3 G b3_8) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
                                  · exact Or.inr (fast10 186332863485505 0 5 4 1 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_1 G b1_4) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186333985265185 0 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186333935130145 0 1 4 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 186059711337505 0 1 9 2 3 7 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186195428979745 0 1 3 2 9 5 4 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 653999421985 0 1 3 7 6 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 (b8_9 G) (b9_2 G b2_9) (b2_0 G b0_2))
          · rcases e39 G with r4_9|b4_9
            · rcases e25 G with r2_9|b2_9
              · exact Or.inl (fast9 92979183755520 2 3 5 10 11 7 6 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_2 G r2_9))
              · exact Or.inr (fast10 186180390057505 0 1 4 8 9 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 186115965548065 0 1 4 9 8 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 b7_10 (b10_11 G) (b11_0 G b0_11))
      · rcases e52 G with r7_8|b7_8
        · rcases e33 G with r3_9|b3_9
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 111705457889280 3 5 4 6 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_3 G r3_9))
            · exact Or.inr (fast10 186042816685345 0 1 9 8 2 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 186186841146145 0 1 2 3 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 185844585939745 0 1 2 3 7 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 b7_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
  · exact Or.inr (fast10 186333700048225 0 6 7 3 2 1 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_1 G b1_2) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_597 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b3_7 : G.blue 3 7) (_r6_11 : G.red 6 11) (r5_7 : G.red 5 7) (b1_2 : G.blue 1 2) (b6_9 : G.blue 6 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e12 G with r1_4|b1_4
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 150634508808225 0 1 4 6 7 5 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e57 G with r8_11|b8_11
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 158845074888225 0 1 4 5 3 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
          · rcases e42 G with r5_6|b5_6
            · rcases e7 G with r0_9|b0_9
              · exact Or.inl (fast9 123799836229665 0 1 4 5 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 158331945833505 0 1 4 2 3 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                · rcases e46 G with r5_10|b5_10
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 148474140229665 0 1 4 6 7 5 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_0 G r0_8))
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 158331090204705 0 1 4 6 7 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
                      · exact Or.inr (fast10 150883610421025 0 1 9 6 7 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact Or.inr (fast10 11202693981985 0 1 9 6 7 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_0 G b0_10))
            · rcases e40 G with r4_10|b4_10
              · rcases e38 G with r4_8|b4_8
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 158846486249505 0 1 4 6 7 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                  · exact Or.inr (fast10 11584976995105 0 1 2 3 7 6 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 11035221705505 0 1 2 3 7 6 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_8 b8_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 11203011761185 0 1 9 2 3 7 6 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_0 G b0_10))
        · exact Or.inr (fast10 169841629610785 0 1 2 3 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e40 G with r4_10|b4_10
      · rcases e44 G with r5_8|b5_8
        · rcases e25 G with r2_9|b2_9
          · exact Or.inl (fast9 53430558531840 2 3 11 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
          · rcases e16 G with r1_8|b1_8
            · exact Or.inl (fast9 167140099817505 0 1 8 5 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) r5_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e59 G with r9_11|b9_11
              · rcases e24 G with r2_8|b2_8
                · exact Or.inl (fast9 123735410745600 2 3 5 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                · rcases e3 G with r0_5|b0_5
                  · rcases e11 G with r1_3|b1_3
                    · exact Or.inl (fast9 167127214927905 0 1 3 5 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 167127212831745 0 5 3 2 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e50 G with r6_10|b6_10
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 158910374019105 0 1 7 6 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 161628283041825 0 1 10 6 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
                              · rcases e20 G with r2_4|b2_4
                                · exact Or.inl (fast9 105915910529280 2 3 5 8 9 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e19 G with r1_11|b1_11
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 52779115041825 0 1 11 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                      · rcases e41 G with r4_11|b4_11
                                        · rcases e33 G with r3_9|b3_9
                                          · exact Or.inl (fast9 158555283267840 2 3 9 8 5 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                                          · rcases e46 G with r5_10|b5_10
                                            · rcases e32 G with r3_8|b3_8
                                              · exact Or.inl (fast9 164941898522880 2 3 8 5 4 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11))
                                              · rcases e42 G with r5_6|b5_6
                                                · rcases e7 G with r0_9|b0_9
                                                  · exact Or.inl (fast9 53431095263265 0 1 11 4 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                                                  · rcases e13 G with r1_5|b1_5
                                                    · rcases e6 G with r0_8|b0_8
                                                      · exact Or.inl (fast9 123735410737185 0 1 5 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                                      · rcases e1 G with r0_3|b0_3
                                                        · exact Or.inl (fast9 123147000256545 0 1 5 4 6 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                                                        · rcases e21 G with r2_5|b2_5
                                                          · rcases e52 G with r7_8|b7_8
                                                            · exact Or.inl (fast9 158911192891425 0 1 5 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                                            · rcases e53 G with r7_9|b7_9
                                                              · exact Or.inl (fast9 164378971471905 0 1 5 4 10 6 7 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_9 r9_11 (r11_0 G r0_11))
                                                              · rcases e8 G with r0_10|b0_10
                                                                · exact Or.inl (fast9 115450737349665 0 1 5 2 3 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                                                · exact Or.inr (fast10 11585255068705 0 1 4 2 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                                          · exact Or.inr (fast10 663442646305 0 1 4 5 2 3 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                                    · exact Or.inr (fast10 582659368225 0 1 5 4 2 3 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 363621463585 0 1 3 8 9 2 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 7179731206945 0 1 2 4 5 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                        · exact Or.inr (fast10 95140656186145 0 1 2 4 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 57610661304865 0 1 11 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 95140660314640 1 2 4 5 11 10 8 9 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_1 G b1_7))
                            · exact Or.inr (fast10 167569306696225 0 1 3 7 6 9 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                        · rcases e47 G with r5_11|b5_11
                          · rcases e2 G with r0_4|b0_4
                            · rcases e19 G with r1_11|b1_11
                              · exact Or.inl (fast9 53074931023905 0 1 11 9 8 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                              · exact Or.inr (fast10 57610661304865 0 1 11 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e46 G with r5_10|b5_10
                                · rcases e21 G with r2_5|b2_5
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 53293121675520 2 3 11 7 6 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                                    · exact Or.inr (fast10 8350859936545 0 1 2 3 7 6 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
                                  · exact Or.inr (fast10 443549366305 0 1 3 7 6 9 8 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) b2_5 (b5_4 G) (b4_0 G b0_4))
                                · exact Or.inr (fast10 9239642374945 0 1 2 7 6 9 8 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                              · exact Or.inr (fast10 167569307337505 0 1 2 7 6 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_0 G b0_4))
                          · exact Or.inr (fast10 94560269343265 0 1 4 5 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 443550347905 0 2 3 7 6 9 8 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_1 G b1_8) b1_4 (b4_5 G) (b5_0 G b0_5))
              · exact Or.inr (fast10 92786443459105 0 1 8 10 11 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 436061051425 0 1 4 5 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 4834103368225 0 1 4 10 8 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · exact Or.inr (fast10 186334304027425 0 1 2 3 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_598 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b3_7 : G.blue 3 7) (r6_11 : G.red 6 11) (b5_7 : G.blue 5 7) (r4_10 : G.red 4 10) (r6_8 : G.red 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · exact Or.inl (fast9 111703630291200 2 3 5 4 10 11 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_2 G r2_9))
  · rcases e19 G with r1_11|b1_11
    · rcases e7 G with r0_9|b0_9
      · exact Or.inl (fast9 53429516255265 0 1 11 3 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
      · rcases e10 G with r1_2|b1_2
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 140740027368225 0 1 2 3 5 4 6 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_7 G r7_11) (r7_0 G r0_7))
          · rcases e47 G with r5_11|b5_11
            · rcases e6 G with r0_8|b0_8
              · exact Or.inl (fast9 105593789498145 0 1 2 3 5 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_0 G r0_8))
              · rcases e33 G with r3_9|b3_9
                · exact Or.inl (fast9 158626136666640 1 2 3 9 8 6 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_1 G r1_11))
                · rcases e50 G with r6_10|b6_10
                  · exact Or.inl (fast9 164929013625360 1 2 3 5 4 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_1 G r1_11))
                  · rcases e2 G with r0_4|b0_4
                    · exact Or.inl (fast9 105555135382305 0 1 2 3 5 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
                    · exact Or.inr (fast10 6895697539585 0 2 3 9 8 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 111276167567905 0 1 9 8 10 11 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · rcases e41 G with r4_11|b4_11
          · rcases e50 G with r6_10|b6_10
            · rcases e24 G with r2_8|b2_8
              · exact Or.inl (fast9 111091345793280 2 3 5 4 10 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_2 G r2_8))
              · rcases e9 G with r0_11|b0_11
                · rcases e23 G with r2_7|b2_7
                  · rcases e47 G with r5_11|b5_11
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 140963334201600 2 3 9 8 6 4 5 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) r5_11 (r11_7 G r7_11) (r7_2 G r2_7))
                      · rcases e1 G with r0_3|b0_3
                        · exact Or.inl (fast9 58276096284705 0 1 11 4 10 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) r4_10 (r10_6 G r6_10) (r6_7 G) (r7_2 G r2_7) (r2_3 G) (r3_0 G r0_3))
                        · rcases e12 G with r1_4|b1_4
                          · exact Or.inl (fast9 158331692078625 0 1 4 5 3 2 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) r6_11 (r11_0 G r0_11))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 52778862143265 0 1 11 4 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 363369800545 0 3 2 8 9 1 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_8 (b8_9 G) (b9_1 G b1_9) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 132668593292065 0 1 2 3 7 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 93013542113280 3 5 4 10 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_3 G r3_9))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e45 G with r5_9|b5_9
                        · exact Or.inl (fast9 53284530880545 0 1 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 167125823285025 0 1 6 4 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 167125824525345 0 1 6 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e27 G with r2_11|b2_11
                                · exact Or.inl (fast9 87962063304225 0 1 6 7 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 108853069443105 0 1 10 6 7 11 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_3 G r3_11) r3_5 (r5_4 G) (r4_0 G r0_4))
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 158690509750305 0 1 6 8 9 4 5 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) r3_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 3661467392545 0 1 10 8 9 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e38 G with r4_8|b4_8
                              · rcases e58 G with r9_10|b9_10
                                · exact Or.inl (fast9 62080615514145 0 1 11 7 6 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                · rcases e46 G with r5_10|b5_10
                                  · rcases e15 G with r1_7|b1_7
                                    · exact Or.inl (fast9 158330553464865 0 1 7 6 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
                                    · rcases e11 G with r1_3|b1_3
                                      · exact Or.inl (fast9 95657621271585 0 1 3 2 11 6 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) r6_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                      · rcases e47 G with r5_11|b5_11
                                        · rcases e8 G with r0_10|b0_10
                                          · exact Or.inl (fast9 62672303772705 0 1 11 2 3 5 4 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_6 r6_10 (r10_0 G r0_10))
                                          · rcases e20 G with r2_4|b2_4
                                            · exact Or.inl (fast9 92395068268800 2 3 5 10 11 7 6 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_4 G r4_8) (r4_2 G r2_4))
                                            · exact Or.inr (fast10 11584658605345 0 1 6 7 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                        · exact Or.inr (fast10 132668593292065 0 1 2 3 7 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                  · exact Or.inr (fast10 7178019707425 0 1 6 7 5 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 718393595425 0 1 6 7 3 2 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 132668368901665 0 1 6 7 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · rcases e18 G with r1_10|b1_10
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 161628283041825 0 1 10 6 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 111276170282785 0 1 9 8 10 11 2 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) b2_7 (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 3661469742625 0 1 10 8 9 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                · rcases e39 G with r4_9|b4_9
                  · rcases e14 G with r1_6|b1_6
                    · rcases e1 G with r0_3|b0_3
                      · exact Or.inl (fast9 94559132946465 0 1 6 7 11 10 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                      · rcases e46 G with r5_10|b5_10
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 95147535040545 0 1 6 7 11 10 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_4 G r4_10) r4_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e23 G with r2_7|b2_7
                            · exact Or.inl (fast9 167126613054480 1 6 7 2 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_1 G r1_11))
                            · rcases e2 G with r0_4|b0_4
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 148434126984225 0 1 6 2 3 5 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_4 G r4_11) (r4_0 G r0_4))
                                · rcases e45 G with r5_9|b5_9
                                  · exact Or.inl (fast9 95108887805985 0 1 6 7 11 10 5 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_4 G r4_9) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 186334209655585 0 1 2 3 7 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                              · exact Or.inr (fast10 186333938210305 0 4 5 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 186042690856225 0 1 9 8 2 3 7 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_5 G b5_7) b5_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186333985265185 0 1 6 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186333940560385 0 2 3 7 5 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e2 G with r0_4|b0_4
              · rcases e20 G with r2_4|b2_4
                · rcases e45 G with r5_9|b5_9
                  · exact Or.inl (fast9 53284530880545 0 1 11 7 6 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                  · rcases e33 G with r3_9|b3_9
                    · exact Or.inl (fast9 53210417559585 0 1 11 6 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) r6_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 52777725626145 0 1 11 7 6 4 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4) (r2_3 G) r3_5 (r5_0 G r0_5))
                      · exact Or.inr (fast10 8350869766945 0 1 2 3 7 6 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                · exact Or.inr (fast10 9523676054305 0 1 2 4 5 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 6895697527585 0 1 2 9 8 10 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
          · exact Or.inr (fast10 132668324196865 0 2 3 7 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
    · rcases e12 G with r1_4|b1_4
      · rcases e4 G with r0_6|b0_6
        · rcases e45 G with r5_9|b5_9
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 92393487689505 0 1 4 10 11 3 2 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_6 G r6_8) (r6_0 G r0_6))
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 148434225157665 0 1 4 5 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
              · rcases e38 G with r4_8|b4_8
                · rcases e2 G with r0_4|b0_4
                  · rcases e10 G with r1_2|b1_2
                    · exact Or.inl (fast9 148434226397985 0 1 2 3 5 4 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 140739522811425 0 1 4 5 3 2 7 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_6 G r6_11) (r6_0 G r0_6))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 92938907615265 0 1 4 10 11 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_6 G r6_11) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                        · exact Or.inr (fast10 57610822780705 0 1 11 10 8 9 2 3 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_0 G b0_5))
                  · exact Or.inr (fast10 5723054044705 0 1 9 8 10 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 57198234737185 0 1 11 10 8 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · exact Or.inr (fast10 57610551204385 0 1 11 10 8 9 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 57610980067105 0 1 11 10 8 9 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
      · exact Or.inr (fast10 186333938210320 1 4 5 7 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_1 G b1_11))

theorem b910_599 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (r7_11 : G.red 7 11) (b3_7 : G.blue 3 7) (r6_11 : G.red 6 11) (b5_7 : G.blue 5 7) (r4_10 : G.red 4 10) (b6_8 : G.blue 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · rcases e59 G with r9_11|b9_11
    · rcases e10 G with r1_2|b1_2
      · rcases e16 G with r1_8|b1_8
        · exact Or.inl (fast9 123733818028560 1 2 3 5 4 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_5 (r5_4 G) r4_6 r6_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8))
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 105555135382305 0 1 2 3 5 11 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 r5_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_0 G r0_4))
          · exact Or.inr (fast10 111276167567905 0 1 9 8 10 11 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
      · rcases e27 G with r2_11|b2_11
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 88248702039585 0 1 8 9 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
          · rcases e39 G with r4_9|b4_9
            · rcases e52 G with r7_8|b7_8
              · exact Or.inl (fast9 158911192899840 2 3 5 4 6 7 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_2 G r2_11))
              · rcases e15 G with r1_7|b1_7
                · exact Or.inl (fast9 87961811645985 0 1 7 6 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 87962063304225 0 1 6 7 11 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 123735410745600 2 3 5 4 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8))
                      · rcases e58 G with r9_10|b9_10
                        · rcases e44 G with r5_8|b5_8
                          · exact Or.inl (fast9 158692720124160 2 3 5 8 9 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 165272609890560 2 3 5 4 9 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_9 r9_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_2 G r2_11))
                            · rcases e41 G with r4_11|b4_11
                              · rcases e19 G with r1_11|b1_11
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 53364975424545 0 1 11 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e46 G with r5_10|b5_10
                                    · rcases e32 G with r3_8|b3_8
                                      · exact Or.inl (fast9 62079457907745 0 1 11 2 3 8 9 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_4 G r4_10) (r4_0 G r0_4))
                                      · rcases e23 G with r2_7|b2_7
                                        · exact Or.inl (fast9 52777976428065 0 1 11 6 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                        · rcases e47 G with r5_11|b5_11
                                          · rcases e25 G with r2_9|b2_9
                                            · exact Or.inl (fast9 60885465384225 0 1 11 3 2 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 r9_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                            · rcases e57 G with r8_11|b8_11
                                              · exact Or.inl (fast9 59734414159905 0 1 11 8 9 10 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_3 G r3_10) r3_5 (r5_4 G) (r4_0 G r0_4))
                                              · exact Or.inr (fast10 167376603599905 0 1 9 2 3 7 6 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 148478471717665 0 1 2 3 7 6 10 11 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_11 G) (b11_5 G b5_11) b5_8 (b8_0 G b0_8))
                                    · exact Or.inr (fast10 6822678272545 0 1 9 8 5 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                · rcases e28 G with r3_4|b3_4
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 161926827352320 2 3 10 9 8 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_9 G r9_10) (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                                    · exact Or.inr (fast10 57214961715745 0 1 11 10 6 7 5 4 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 (b8_2 G b2_8) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 5524208261665 0 1 7 6 10 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                              · exact Or.inr (fast10 131981179750945 0 1 6 7 5 4 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_0 G b0_2))
                        · rcases e41 G with r4_11|b4_11
                          · rcases e19 G with r1_11|b1_11
                            · rcases e46 G with r5_10|b5_10
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 53364975424545 0 1 11 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                · rcases e23 G with r2_7|b2_7
                                  · exact Or.inl (fast9 52777976428065 0 1 11 6 7 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                  · rcases e47 G with r5_11|b5_11
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 52779115041825 0 1 11 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                      · rcases e32 G with r3_8|b3_8
                                        · exact Or.inl (fast9 60769501274145 0 1 11 9 8 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e9 G with r0_11|b0_11
                                          · rcases e22 G with r2_6|b2_6
                                            · exact Or.inl (fast9 60473215640865 0 1 11 6 2 3 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_2 G r2_6) (r2_3 G) r3_10 (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
                                            · rcases e57 G with r8_11|b8_11
                                              · rcases e25 G with r2_9|b2_9
                                                · exact Or.inl (fast9 53137344394785 0 1 11 8 9 2 3 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_5 (r5_4 G) (r4_0 G r0_4))
                                                · rcases e28 G with r3_4|b3_4
                                                  · rcases e53 G with r7_9|b7_9
                                                    · exact Or.inl (fast9 158846768390400 2 3 5 4 6 7 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_2 G r2_11))
                                                    · rcases e12 G with r1_4|b1_4
                                                      · rcases e20 G with r2_4|b2_4
                                                        · rcases e4 G with r0_6|b0_6
                                                          · exact Or.inl (fast9 148434227254305 0 1 4 2 3 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                          · rcases e38 G with r4_8|b4_8
                                                            · rcases e7 G with r0_9|b0_9
                                                              · exact Or.inl (fast9 149052551549985 0 1 4 2 3 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                                              · rcases e54 G with r7_10|b7_10
                                                                · exact Or.inl (fast9 164928757650465 0 1 4 2 3 10 7 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_0 G r0_11))
                                                                · rcases e49 G with r6_9|b6_9
                                                                  · exact Or.inl (fast9 158765734437120 2 3 5 4 8 9 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_2 G r2_11))
                                                                  · rcases e37 G with r4_7|b4_7
                                                                    · rcases e3 G with r0_5|b0_5
                                                                      · exact Or.inl (fast9 105554535221025 0 1 4 6 7 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                                      · rcases e42 G with r5_6|b5_6
                                                                        · exact Or.inl (fast9 158331945833505 0 1 4 2 3 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                                                                        · exact Or.inr (fast10 8132682072865 0 1 2 3 8 9 10 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
                                                                    · rcases e3 G with r0_5|b0_5
                                                                      · exact Or.inl (fast9 105554535221025 0 1 4 6 7 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                                      · exact Or.inr (fast10 436067713825 0 1 2 3 8 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                                            · exact Or.inr (fast10 234520794145 0 1 9 2 3 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                                                        · rcases e3 G with r0_5|b0_5
                                                          · exact Or.inl (fast9 105554535221025 0 1 4 6 7 11 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_0 G r0_5))
                                                          · exact Or.inr (fast10 507941312545 0 1 6 7 3 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) b3_8 (b8_9 G) (b9_2 G b2_9) b2_4 (b4_5 G) (b5_0 G b0_5))
                                                      · rcases e8 G with r0_10|b0_10
                                                        · exact Or.inl (fast9 62673328177185 0 1 11 7 6 4 5 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_10 (r10_0 G r0_10))
                                                        · exact Or.inr (fast10 11649297905185 0 1 4 5 7 2 3 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                                  · exact Or.inr (fast10 662554703905 0 1 6 7 5 4 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 92593740347425 0 1 9 10 11 8 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_7 G) (b7_0 G b0_7))
                                          · exact Or.inr (fast10 186398728536865 0 1 2 3 7 6 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                    · exact Or.inr (fast10 132604168782625 0 1 2 3 7 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                              · rcases e30 G with r3_6|b3_6
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 53364975424545 0 1 11 2 3 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e5 G with r0_7|b0_7
                                      · exact Or.inl (fast9 52779115041825 0 1 11 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 (r5_4 G) r4_6 (r6_7 G) (r7_0 G r0_7))
                                      · rcases e28 G with r3_4|b3_4
                                        · rcases e44 G with r5_8|b5_8
                                          · exact Or.inl (fast9 53356385621025 0 1 11 2 3 5 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                          · rcases e42 G with r5_6|b5_6
                                            · exact Or.inl (fast9 52777722673185 0 1 11 7 6 5 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_3 G r3_5) (r3_2 G) r2_4 (r4_0 G r0_4))
                                            · exact Or.inr (fast10 9458968183585 0 1 2 3 7 6 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 7733783118625 0 1 2 3 4 5 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 9939687265825 0 1 6 7 3 2 4 5 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_0 G b0_8))
                                · exact Or.inr (fast10 5787340544545 0 1 8 9 10 5 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 57546236795425 0 1 11 10 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 131981179750945 0 1 6 7 5 4 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_0 G b0_2))
                    · rcases e41 G with r4_11|b4_11
                      · rcases e47 G with r5_11|b5_11
                        · rcases e45 G with r5_9|b5_9
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 158628295614720 2 3 5 9 8 4 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_6 (r6_7 G) r7_11 (r11_2 G r2_11))
                            · exact Or.inr (fast10 8827287542305 0 1 6 7 5 4 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 9239604009505 0 1 6 7 5 9 8 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                        · exact Or.inr (fast10 131955695852065 0 1 8 6 7 5 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 131942525082145 0 1 6 7 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
            · rcases e8 G with r0_10|b0_10
              · rcases e14 G with r1_6|b1_6
                · exact Or.inl (fast9 150633148868385 0 1 6 4 5 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (fast10 362982840865 0 1 6 8 9 4 5 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 11584875741985 0 1 2 3 7 5 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_0 G b0_10))
        · rcases e3 G with r0_5|b0_5
          · rcases e12 G with r1_4|b1_4
            · rcases e4 G with r0_6|b0_6
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 140739522811425 0 1 4 5 3 2 7 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_7 r7_11 (r11_6 G r6_11) (r6_0 G r0_6))
                · rcases e24 G with r2_8|b2_8
                  · exact Or.inl (fast9 141244448785665 0 4 5 3 2 8 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_0 G r0_6))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 148434225157665 0 1 4 5 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 88248851914785 0 1 8 9 11 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
                      · rcases e8 G with r0_10|b0_10
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 141218680100385 0 1 4 5 3 2 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_9 r9_11 (r11_6 G r6_11) (r6_0 G r0_6))
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 141244449902625 0 1 4 5 3 8 9 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_0 G r0_6))
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 97857666834465 0 1 6 7 11 3 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_10 (r10_0 G r0_10))
                              · rcases e41 G with r4_11|b4_11
                                · rcases e38 G with r4_8|b4_8
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 80634563723265 0 6 7 11 9 8 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 167350807562785 0 1 9 8 6 7 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                  · exact Or.inr (fast10 167156961905185 0 1 6 7 5 4 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
                                · exact Or.inr (fast10 131981179750945 0 1 6 7 5 4 11 10 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_0 G b0_2))
                        · exact Or.inr (fast10 169549823506465 0 1 9 8 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 111276596430625 0 1 9 8 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 167157279427105 0 1 4 5 7 6 8 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_0 G b0_2))
          · exact Or.inr (fast10 111276439144225 0 1 9 8 10 11 2 3 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_0 G b0_5))
    · exact Or.inr (fast10 76100495514145 0 1 9 11 10 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
  · rcases e26 G with r2_10|b2_10
    · rcases e59 G with r9_11|b9_11
      · rcases e13 G with r1_5|b1_5
        · rcases e5 G with r0_7|b0_7
          · exact Or.inl (fast9 6599623525665 0 1 5 3 2 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_4 G r4_10) r4_6 (r6_7 G) (r7_0 G r0_7))
          · rcases e11 G with r1_3|b1_3
            · exact Or.inl (fast9 92360714756880 1 3 2 10 11 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_1 G r1_5))
            · exact Or.inr (fast10 371642217025 0 2 3 1 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))
        · exact Or.inr (fast10 507973874305 0 2 3 7 6 8 9 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_1 G b1_9) b1_5 (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 76100495514145 0 1 9 11 10 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
    · exact Or.inr (fast10 5723054044705 0 1 9 8 10 2 3 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) (b4_0 G b0_4))

theorem b910_600 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (_b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r3_6 : G.red 3 6) (r2_5 : G.red 2 5) (r0_6 : G.red 0 6) (_b1_10 : G.blue 1 10) (r5_7 : G.red 5 7) (b9_10 : G.blue 9 10) (r3_8 : G.red 3 8) (r9_11 : G.red 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e8 G with r0_10|b0_10
  · exact Or.inl (fast9 151139937112065 0 6 4 5 3 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
  · rcases e16 G with r1_8|b1_8
    · exact Or.inl (fast9 88248851914785 0 1 8 9 11 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_3 G r3_11) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
    · rcases e19 G with r1_11|b1_11
      · exact Or.inl (fast9 53073069760545 0 1 11 9 8 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_6 (r6_0 G r0_6))
      · rcases e40 G with r4_10|b4_10
        · exact Or.inl (fast9 130331657441280 3 5 7 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_5 r5_7 (r7_6 G) (r6_4 G r4_6) r4_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8))
        · rcases e48 G with r6_8|b6_8
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 113612682174720 2 3 6 8 9 11 10 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_7 G r7_10) (r7_5 G r5_7) (r5_2 G r2_5))
            · rcases e26 G with r2_10|b2_10
              · exact Or.inl (fast9 151139986448640 2 3 5 4 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_5 (r5_4 G) r4_6 r6_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10))
              · rcases e28 G with r3_4|b3_4
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 158909532955905 0 6 4 5 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 53074899575040 2 3 11 9 8 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 106068666504225 0 1 5 2 3 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 53074648899840 2 3 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                          · rcases e31 G with r3_7|b3_7
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 74036773658880 2 3 10 11 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                              · exact Or.inr (fast10 130470371349520 1 5 4 2 3 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 11649833788705 0 1 5 4 2 3 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 181709739261985 0 1 8 9 10 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_0 G b0_11))
                · rcases e53 G with r7_9|b7_9
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 53074900558080 2 3 11 9 8 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5))
                    · exact Or.inr (fast10 111340316826145 0 1 8 9 10 11 7 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                  · exact Or.inr (fast10 113538803210785 0 1 8 9 7 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · rcases e34 G with r3_10|b3_10
            · rcases e20 G with r2_4|b2_4
              · rcases e45 G with r5_9|b5_9
                · exact Or.inl (fast9 74012896600320 2 3 10 11 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_4 G r4_6) (r4_2 G r2_4))
                · exact Or.inr (fast10 64279647158305 0 1 11 7 6 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 132166428723745 0 1 9 8 6 7 11 10 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4) (b2_0 G b0_2))
            · exact Or.inr (fast10 132166428170785 0 1 9 8 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))

theorem b910_601 (b0_2 : G.blue 0 2) (r4_6 : G.red 4 6) (b8_10 : G.blue 8 10) (b1_9 : G.blue 1 9) (r3_11 : G.red 3 11) (r3_5 : G.red 3 5) (b7_11 : G.blue 7 11) (r3_6 : G.red 3 6) (r2_5 : G.red 2 5) (r0_6 : G.red 0 6) (b1_10 : G.blue 1 10) (r5_7 : G.red 5 7) (b9_10 : G.blue 9 10) (r3_8 : G.red 3 8) (b9_11 : G.blue 9 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e12 G with r1_4|b1_4
  · rcases e7 G with r0_9|b0_9
    · exact Or.inl (fast9 654282289185 0 1 4 5 7 6 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) r3_8 (r8_9 G) (r9_0 G r0_9))
    · rcases e8 G with r0_10|b0_10
      · exact Or.inl (fast9 150634540265505 0 1 4 5 7 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_0 G r0_10))
      · rcases e53 G with r7_9|b7_9
        · exact Or.inl (fast9 509109030945 0 1 4 5 3 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
        · rcases e20 G with r2_4|b2_4
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 113251996357665 0 1 4 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 28075840545 0 1 4 2 3 8 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_5 G r5_8) r5_7 (r7_6 G) (r6_0 G r0_6))
              · rcases e28 G with r3_4|b3_4
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 70371050214945 0 1 4 11 3 2 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 131941550744865 0 1 4 5 2 3 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                    · exact Or.inr (fast10 134366061002785 0 1 9 8 5 4 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 76098238454305 0 1 9 11 10 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
          · rcases e42 G with r5_6|b5_6
            · rcases e45 G with r5_9|b5_9
              · rcases e31 G with r3_7|b3_7
                · exact Or.inl (fast9 371670085665 0 1 4 5 9 8 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) (r6_0 G r0_6))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 19485906465 0 1 4 8 3 2 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_3 G r3_8) (r3_2 G) r2_5 r5_7 (r7_6 G) (r6_0 G r0_6))
                  · exact Or.inr (fast10 169550276818465 0 1 9 8 4 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_2 G b2_4) (b2_3 G) b3_7 b7_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e15 G with r1_7|b1_7
                · rcases e22 G with r2_6|b2_6
                  · rcases e49 G with r6_9|b6_9
                    · exact Or.inl (fast9 579975996705 0 1 4 5 2 3 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                    · exact Or.inr (fast10 74149767219745 0 1 10 11 7 6 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                  · exact Or.inr (fast10 169533218555425 0 1 9 5 4 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 76373922744865 0 1 7 11 10 8 9 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
            · exact Or.inr (fast10 92566872197665 0 1 9 10 11 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
  · rcases e44 G with r5_8|b5_8
    · rcases e8 G with r0_10|b0_10
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 150783522074625 0 9 8 5 4 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 150646083121185 0 1 8 5 4 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_6 (r6_3 G r3_6) r3_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e14 G with r1_6|b1_6
            · exact Or.inl (fast9 150633148872225 0 1 6 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e33 G with r3_9|b3_9
              · exact Or.inl (fast9 151066922676225 0 6 4 5 8 9 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_0 G r0_10))
              · exact Or.inr (fast10 95138944686625 0 1 6 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · rcases e19 G with r1_11|b1_11
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 53429484797985 0 1 11 3 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 57174763525665 0 1 11 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
            · rcases e48 G with r6_8|b6_8
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 57174762293025 0 1 11 10 4 5 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_6 (r6_0 G r0_6))
                · rcases e52 G with r7_8|b7_8
                  · exact Or.inl (fast9 52808927692065 0 1 11 3 2 5 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 52778864362785 0 1 11 3 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                    · exact Or.inr (fast10 130470369252385 0 1 4 2 3 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_11 G) (b11_7 G b7_11) b7_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 132166428170785 0 1 9 8 6 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · rcases e33 G with r3_9|b3_9
          · rcases e10 G with r1_2|b1_2
            · exact Or.inl (fast9 369526063905 0 1 2 3 9 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
            · rcases e16 G with r1_8|b1_8
              · exact Or.inl (fast9 287921690145 0 1 8 9 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_5 (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e49 G with r6_9|b6_9
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 57691453006080 2 3 11 10 7 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 57690111156480 2 3 11 10 4 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) r4_6 r6_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                    · rcases e42 G with r5_6|b5_6
                      · rcases e31 G with r3_7|b3_7
                        · rcases e15 G with r1_7|b1_7
                          · exact Or.inl (fast9 580783195425 0 1 7 3 2 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 151002529624320 2 5 4 6 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r2_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_2 G r2_10))
                            · rcases e28 G with r3_4|b3_4
                              · rcases e11 G with r1_3|b1_3
                                · rcases e6 G with r0_8|b0_8
                                  · exact Or.inl (fast9 588533609505 0 1 3 2 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e34 G with r3_10|b3_10
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 92384905408545 0 1 3 10 11 8 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_5 G r5_8) (r5_4 G) r4_6 (r6_0 G r0_6))
                                      · rcases e41 G with r4_11|b4_11
                                        · exact Or.inl (fast9 92361282957345 0 1 3 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                        · rcases e51 G with r6_11|b6_11
                                          · rcases e7 G with r0_9|b0_9
                                            · exact Or.inl (fast9 654537142305 0 1 3 4 6 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 r4_6 (r6_7 G) (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                                            · rcases e3 G with r0_5|b0_5
                                              · exact Or.inl (fast9 92874482921505 0 1 3 10 11 6 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                                              · rcases e48 G with r6_8|b6_8
                                                · rcases e50 G with r6_10|b6_10
                                                  · rcases e53 G with r7_9|b7_9
                                                    · exact Or.inl (fast9 517162939425 0 1 3 2 5 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                                    · rcases e22 G with r2_6|b2_6
                                                      · rcases e14 G with r1_6|b1_6
                                                        · rcases e9 G with r0_11|b0_11
                                                          · exact Or.inl (fast9 167125890511905 0 1 3 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                                          · rcases e2 G with r0_4|b0_4
                                                            · exact Or.inl (fast9 506946204705 0 1 3 2 5 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                                                            · rcases e23 G with r2_7|b2_7
                                                              · exact Or.inl (fast9 581320061985 0 1 3 2 7 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_7 (r7_5 G r5_7) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                                              · exact Or.inr (fast10 148804521755425 0 1 2 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                        · exact Or.inr (fast10 148804572086305 0 1 6 7 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                      · exact Or.inr (fast10 9239895016225 0 1 2 6 7 9 8 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 146742736125985 0 1 7 6 10 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) b9_11 (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                                · exact Or.inr (fast10 148868744937505 0 1 7 6 8 9 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                          · rcases e45 G with r5_9|b5_9
                                            · rcases e46 G with r5_10|b5_10
                                              · exact Or.inl (fast9 76446280200225 0 1 3 11 10 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                              · exact Or.inr (fast10 146898203901985 0 1 4 5 10 7 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 134512340303905 0 1 4 5 9 8 11 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_6 G b6_11) (b6_7 G) b7_10 (b10_0 G b0_10))
                                    · rcases e37 G with r4_7|b4_7
                                      · exact Or.inl (fast9 581051953185 0 1 3 7 4 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e45 G with r5_9|b5_9
                                          · rcases e48 G with r6_8|b6_8
                                            · rcases e50 G with r6_10|b6_10
                                              · rcases e2 G with r0_4|b0_4
                                                · exact Or.inl (fast9 506946204705 0 1 3 2 5 8 9 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_0 G r0_4))
                                                · rcases e47 G with r5_11|b5_11
                                                  · exact Or.inl (fast9 132302329884705 0 1 3 8 9 5 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) r5_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                  · exact Or.inr (fast10 146896479208225 0 1 2 3 10 4 5 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_4 G b4_10) (b4_5 G) b5_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                              · exact Or.inr (fast10 146898451186465 0 1 2 3 10 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 9304057027105 0 1 4 7 6 8 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
                                          · exact Or.inr (fast10 6160602579745 0 1 2 3 10 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 149096904393505 0 1 2 6 7 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_4 G b4_7) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e13 G with r1_5|b1_5
                                    · exact Or.inl (fast9 588531520545 0 1 5 2 3 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_4 r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                                    · rcases e39 G with r4_9|b4_9
                                      · exact Or.inl (fast9 589256148225 0 6 7 3 2 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                                      · rcases e22 G with r2_6|b2_6
                                        · rcases e23 G with r2_7|b2_7
                                          · exact Or.inl (fast9 589790672385 0 6 4 5 7 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_9 (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 148805856266785 0 1 5 4 9 8 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_0 G b0_2))
                                        · exact Or.inr (fast10 134730523620385 0 1 3 2 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                                  · rcases e50 G with r6_10|b6_10
                                    · rcases e27 G with r2_11|b2_11
                                      · exact Or.inl (fast9 167559680958720 2 3 4 5 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_2 G r2_11))
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 167560217825280 3 7 4 5 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_3 G r3_11))
                                        · rcases e45 G with r5_9|b5_9
                                          · rcases e39 G with r4_9|b4_9
                                            · exact Or.inl (fast9 57690094444800 2 3 11 10 6 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                                            · exact Or.inr (fast10 111713978954785 0 1 3 2 10 11 7 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) b4_9 (b9_8 G) (b8_0 G b0_8))
                                          · exact Or.inr (fast10 93022021157665 0 1 2 10 11 7 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_11 G) (b11_7 G b7_11) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 146898451182625 0 1 3 2 10 6 7 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                              · rcases e46 G with r5_10|b5_10
                                · rcases e52 G with r7_8|b7_8
                                  · exact Or.inl (fast9 167414158725120 3 7 8 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11))
                                  · exact Or.inr (fast10 113611280783905 0 1 7 8 9 11 10 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_4 G b4_10) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 94845770701345 0 1 8 9 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
                        · rcases e50 G with r6_10|b6_10
                          · rcases e38 G with r4_8|b4_8
                            · exact Or.inl (fast9 57617080131840 2 3 11 10 6 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5))
                            · exact Or.inr (fast10 130105297050145 0 1 4 8 9 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                          · exact Or.inr (fast10 94848027761185 0 1 8 9 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                      · exact Or.inr (fast10 134730527997985 0 1 4 5 6 7 11 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_0 G b0_10))
                · rcases e31 G with r3_7|b3_7
                  · rcases e46 G with r5_10|b5_10
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 111703547408385 0 6 4 5 10 11 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) r3_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 298657984545 0 1 3 9 8 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e22 G with r2_6|b2_6
                              · rcases e3 G with r0_5|b0_5
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 94575338729505 0 1 3 8 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 r8_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_6 (r6_0 G r0_6))
                                  · rcases e20 G with r2_4|b2_4
                                    · exact Or.inl (fast9 296510502945 0 1 3 9 8 5 4 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) r2_6 (r6_0 G r0_6))
                                    · exact Or.inr (fast10 169841629856545 0 1 2 4 7 6 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_4 b4_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 92786454495265 0 1 8 10 11 9 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 298658967585 0 1 3 9 8 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 169906020942625 0 1 2 6 7 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 (b6_7 G) (b7_4 G b4_7) b4_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                            · exact Or.inr (fast10 11585255195425 0 1 2 3 4 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 169760847311425 0 2 3 1 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · rcases e2 G with r0_4|b0_4
                      · rcases e23 G with r2_7|b2_7
                        · exact Or.inl (fast9 363079034625 0 4 5 8 9 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_7 (r7_6 G) (r6_0 G r0_6))
                        · exact Or.inr (fast10 6006918810145 0 1 4 5 10 8 9 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) (b2_0 G b0_2))
                      · exact Or.inr (fast10 132230862733345 0 1 8 9 6 7 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 92786443459105 0 1 8 10 11 9 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
          · rcases e42 G with r5_6|b5_6
            · rcases e50 G with r6_10|b6_10
              · rcases e37 G with r4_7|b4_7
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 57690094444800 2 3 11 10 6 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) r4_9 (r9_8 G) (r8_5 G r5_8) (r5_2 G r2_5))
                  · rcases e47 G with r5_11|b5_11
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 148723284844800 2 3 8 9 7 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_10 (r10_11 G) (r11_5 G r5_11) (r5_2 G r2_5))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 653679425025 0 6 7 4 5 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 15190148385 0 1 8 3 2 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_5 (r5_4 G) r4_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e22 G with r2_6|b2_6
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 57827531301120 2 3 11 10 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_4 G r4_6) (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9))
                              · rcases e49 G with r6_9|b6_9
                                · rcases e31 G with r3_7|b3_7
                                  · exact Or.inl (fast9 167560217825280 3 7 4 5 8 9 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r3_7 (r7_4 G r4_7) (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) r6_10 (r10_11 G) (r11_3 G r3_11))
                                  · exact Or.inr (fast10 130040872540705 0 1 4 9 8 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 92923345541665 0 1 8 10 11 7 6 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_7 G b7_11) (b7_6 G) b6_9 (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                            · exact Or.inr (fast10 169601933727265 0 1 4 9 3 2 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_3 G b3_9) (b3_2 G) b2_6 (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 95137825004065 0 1 4 5 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
                · exact Or.inr (fast10 95138894551585 0 1 4 7 11 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 b7_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
              · exact Or.inr (fast10 59954606152225 0 1 11 7 6 10 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 123696757053985 0 1 4 5 6 7 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
    · rcases e23 G with r2_7|b2_7
      · rcases e33 G with r3_9|b3_9
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 14654391585 0 1 8 3 2 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_3 G r3_8) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
          · rcases e34 G with r3_10|b3_10
            · rcases e19 G with r1_11|b1_11
              · exact Or.inl (fast9 52778327622945 0 1 11 3 2 7 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_5 G r5_7) (r5_4 G) r4_6 (r6_0 G r0_6))
              · rcases e28 G with r3_4|b3_4
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150634473158145 0 6 4 5 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_4 G r4_6) (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e49 G with r6_9|b6_9
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 74101198168320 2 3 10 11 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_6 G r6_9) (r6_4 G r4_6) (r4_5 G) (r5_2 G r2_5))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 588533609505 0 1 3 2 5 4 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e40 G with r4_10|b4_10
                            · exact Or.inl (fast9 4400351622945 0 1 3 10 4 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                            · rcases e42 G with r5_6|b5_6
                              · rcases e50 G with r6_10|b6_10
                                · rcases e9 G with r0_11|b0_11
                                  · exact Or.inl (fast9 167125890511905 0 1 3 2 5 4 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 579977229345 0 1 3 2 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                                    · rcases e41 G with r4_11|b4_11
                                      · exact Or.inl (fast9 131941551977505 0 1 3 2 5 4 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                      · rcases e48 G with r6_8|b6_8
                                        · rcases e7 G with r0_9|b0_9
                                          · exact Or.inl (fast9 652958118945 0 1 3 2 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_6 r6_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e53 G with r7_9|b7_9
                                            · exact Or.inl (fast9 517162939425 0 1 3 2 5 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_7 r7_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                            · rcases e20 G with r2_4|b2_4
                                              · rcases e27 G with r2_11|b2_11
                                                · exact Or.inl (fast9 131941551846945 0 1 3 4 5 2 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                                                · rcases e22 G with r2_6|b2_6
                                                  · rcases e51 G with r6_11|b6_11
                                                    · rcases e26 G with r2_10|b2_10
                                                      · exact Or.inl (fast9 148434226263585 0 1 3 4 5 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                                      · exact Or.inr (fast10 151068768143905 0 1 4 5 8 9 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) b7_11 (b11_10 G) (b10_2 G b2_10) (b2_0 G b0_2))
                                                    · exact Or.inr (fast10 158765483756065 0 1 4 5 8 9 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) b6_11 (b11_2 G b2_11) (b2_0 G b0_2))
                                                  · exact Or.inr (fast10 176357669800225 0 1 4 5 8 9 7 6 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_2 G b2_6) b2_11 (b11_0 G b0_11))
                                              · exact Or.inr (fast10 74111011850785 0 1 10 11 7 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_7 G b7_11) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_0 G b0_2))
                                        · rcases e31 G with r3_7|b3_7
                                          · rcases e45 G with r5_9|b5_9
                                            · exact Or.inl (fast9 363082037025 0 1 3 8 9 5 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) r2_7 (r7_6 G) (r6_0 G r0_6))
                                            · exact Or.inr (fast10 169696427180065 0 1 4 5 9 8 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                                          · exact Or.inr (fast10 123581245921825 0 1 4 5 8 9 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) (b2_0 G b0_2))
                                · exact Or.inr (fast10 134576513155105 0 1 4 5 8 9 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_7 G b7_11) (b7_6 G) b6_10 (b10_0 G b0_10))
                              · exact Or.inr (fast10 134794952507425 0 1 4 5 6 7 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 169904617894465 0 2 3 1 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_2 (b2_3 G) (b3_1 G b1_3) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169760851689505 0 1 4 5 8 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 76098238454305 0 1 9 11 10 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_5 G b5_8) (b5_4 G) (b4_3 G b3_4) (b3_2 G) (b2_0 G b0_2))
            · exact Or.inr (fast10 132375191460385 0 1 4 5 8 9 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) (b2_0 G b0_2))
        · exact Or.inr (fast10 130313607158305 0 1 4 5 8 10 11 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_3 G b3_9) (b3_2 G) (b2_0 G b0_2))
      · exact Or.inr (fast10 148870281759265 0 1 4 5 8 9 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_2 G b2_7) (b2_0 G b0_2))
end WildCycles.Offset
