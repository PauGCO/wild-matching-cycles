import OffsetRules
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
namespace WildCycles.Offset
variable (G : Game 12)

theorem b910_332 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (b1_8 : G.blue 1 8) (r2_5 : G.red 2 5) (b3_7 : G.blue 3 7) (r0_5 : G.red 0 5) (b9_10 : G.blue 9 10) (r0_4 : G.red 0 4) (r2_4 : G.red 2 4) (r1_5 : G.red 1 5) (r2_11 : G.red 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e1 G with r0_3|b0_3
  · rcases e52 G with r7_8|b7_8
    · rcases e54 G with r7_10|b7_10
      · exact Or.inl (fast9 148732036253985 0 1 5 9 8 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
      · rcases e50 G with r6_10|b6_10
        · exact Or.inl (fast9 57756129165825 0 2 11 10 6 7 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
        · rcases e51 G with r6_11|b6_11
          · exact Or.inl (fast9 141035572300065 0 1 5 9 8 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
          · rcases e25 G with r2_9|b2_9
            · rcases e14 G with r1_6|b1_6
              · exact Or.inl (fast9 434925733665 0 1 6 7 8 9 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) r2_4 (r4_5 G) (r5_0 G r0_5))
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 371383637025 0 1 5 2 9 8 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 444683519265 0 1 5 4 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 298083981345 0 1 5 9 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 123443268851745 0 1 5 9 8 7 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                      · exact Or.inr (fast10 111340484069665 0 1 8 9 10 11 7 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_7 G b7_11) (b7_3 G b3_7) (b3_2 G) b2_6 (b6_0 G b0_6))
            · rcases e4 G with r0_6|b0_6
              · exact Or.inl (fast9 444685624065 0 3 2 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (fast10 167569122149665 0 1 7 3 2 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
    · rcases e7 G with r0_9|b0_9
      · rcases e48 G with r6_8|b6_8
        · rcases e54 G with r7_10|b7_10
          · exact Or.inl (fast9 57755877507585 0 2 11 10 7 6 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
          · rcases e50 G with r6_10|b6_10
            · exact Or.inl (fast9 95210955605025 0 1 5 2 11 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_11 (r11_10 G) (r10_6 G r6_10) r6_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (fast9 88615496451105 0 1 5 2 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 654566556705 0 1 5 2 4 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_4 r4_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e23 G with r2_7|b2_7
                  · exact Or.inl (fast9 654566491425 0 1 5 4 2 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e46 G with r5_10|b5_10
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 76381855687425 0 3 2 11 10 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                      · exact Or.inr (fast10 111341020936225 0 1 8 9 10 11 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 106068666746145 0 1 5 4 2 11 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                        · exact Or.inr (fast10 113250679739425 0 1 7 2 3 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 59672823865600 2 3 11 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_9 G b9_11) (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
        · rcases e57 G with r8_11|b8_11
          · rcases e34 G with r3_10|b3_10
            · exact Or.inl (fast9 130395210273825 0 1 5 2 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) (r2_3 G) r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 74101078136865 0 1 10 11 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
              · rcases e29 G with r3_5|b3_5
                · rcases e40 G with r4_10|b4_10
                  · exact Or.inl (fast9 130395210581025 0 1 5 2 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                  · rcases e26 G with r2_10|b2_10
                    · exact Or.inl (fast9 130395210269985 0 1 5 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 113251999302945 0 1 5 3 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 132310916662305 0 1 5 2 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) r8_11 (r11_10 G) (r10_6 G r6_10) (r6_0 G r0_6))
                            · rcases e55 G with r7_11|b7_11
                              · exact Or.inl (fast9 123516971123745 0 1 5 2 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                              · rcases e46 G with r5_10|b5_10
                                · exact Or.inl (fast9 92865786058785 0 1 5 10 11 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 106132940604705 0 1 5 3 2 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                                  · exact Or.inr (fast10 64279648149760 2 3 11 7 6 8 9 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_7 G b7_11) (b7_6 G) b6_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_10 (b10_2 G b2_10))
                          · exact Or.inr (fast10 111712686864400 1 7 6 4 10 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_8 G) (b8_1 G b1_8))
                      · rcases e39 G with r4_9|b4_9
                        · exact Or.inl (fast9 106132940604705 0 1 5 3 2 11 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_0 G r0_4))
                        · exact Or.inr (fast10 6887416629025 0 1 8 9 4 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 132603413028880 1 7 6 4 5 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
          · rcases e46 G with r5_10|b5_10
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 93011814938145 0 1 5 10 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 93011815368225 0 1 5 10 11 2 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_2 G r2_11) r2_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                · rcases e4 G with r0_6|b0_6
                  · rcases e54 G with r7_10|b7_10
                    · exact Or.inl (fast9 113251999548705 0 1 5 4 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                    · rcases e55 G with r7_11|b7_11
                      · exact Or.inl (fast9 129744676070145 0 3 2 4 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e12 G with r1_4|b1_4
                        · rcases e25 G with r2_9|b2_9
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 92842314696225 0 1 5 10 11 2 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 95210842555425 0 1 4 2 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e11 G with r1_3|b1_3
                                · rcases e8 G with r0_10|b0_10
                                  · exact Or.inl (fast9 150770535393105 0 9 5 4 1 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_5 G r5_9) (r5_4 G) (r4_1 G r1_4) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 169355734515745 0 1 7 6 4 5 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_3 G b3_8) b3_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 57546815053840 1 3 11 10 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_1 G b1_7))
                          · rcases e44 G with r5_8|b5_8
                            · exact Or.inl (fast9 95210842555425 0 1 4 2 11 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_11 (r11_10 G) (r10_5 G r5_10) r5_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 151351231586560 2 3 7 6 4 5 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_2 G b2_9))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 95147256710145 0 6 7 2 11 10 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) r2_11 (r11_10 G) (r10_5 G r5_10) r5_9 (r9_8 G) (r8_0 G r0_8))
                            · exact Or.inr (fast10 132604229804065 0 1 4 6 7 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 132603944527120 1 4 6 7 2 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e12 G with r1_4|b1_4
                      · rcases e51 G with r6_11|b6_11
                        · exact Or.inl (fast9 131942847808545 0 1 4 2 7 6 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_7 (r7_6 G) r6_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 111703513827105 0 1 4 5 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 167633546659105 0 1 7 3 2 8 9 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                      · exact Or.inr (fast10 130105733251105 0 1 4 8 9 10 11 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 113839081280545 0 1 7 2 3 11 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
            · rcases e24 G with r2_8|b2_8
              · rcases e9 G with r0_11|b0_11
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 167422123341345 0 1 5 9 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 167127498884385 0 1 5 4 2 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 111703512844065 0 1 5 4 10 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 113251999548705 0 1 5 4 2 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 74174094181665 0 1 10 11 2 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_9 G) (r9_5 G r5_9) (r5_4 G) (r4_0 G r0_4))
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 371669075745 0 1 5 4 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e11 G with r1_3|b1_3
                                    · rcases e29 G with r3_5|b3_5
                                      · exact Or.inl (fast9 371669874465 0 1 3 5 9 8 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 r5_9 (r9_8 G) (r8_2 G r2_8) r2_7 (r7_6 G) (r6_0 G r0_6))
                                      · exact Or.inr (fast10 132603413028880 1 7 6 4 5 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                                    · exact Or.inr (fast10 57692841713680 1 3 11 10 5 4 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_1 G b1_7))
                                  · exact Or.inr (fast10 9458683359760 1 2 3 7 6 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                          · rcases e25 G with r2_9|b2_9
                            · rcases e28 G with r3_4|b3_4
                              · rcases e18 G with r1_10|b1_10
                                · exact Or.inl (fast9 74285763224865 0 1 10 11 2 3 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_4 (r4_5 G) r5_9 (r9_0 G r0_9))
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 158772059461665 0 1 5 4 3 9 8 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_3 G r3_4) r3_9 (r9_8 G) (r8_2 G r2_8) r2_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 113537637240865 0 1 8 9 3 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                              · exact Or.inr (fast10 5787911421985 0 1 8 9 10 5 4 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) b3_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 151076447733025 0 1 7 3 2 9 8 11 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_6 G b6_10) (b6_0 G b0_6))
                    · exact Or.inr (fast10 59737248375040 2 3 11 8 9 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                · exact Or.inr (fast10 184207731392545 0 1 7 6 4 5 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_0 G b0_11))
              · exact Or.inr (fast10 129785914493200 1 7 6 4 5 10 11 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_1 G b1_8))
      · rcases e22 G with r2_6|b2_6
        · rcases e47 G with r5_11|b5_11
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 75868033554465 0 1 5 11 10 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_0 G r0_3))
            · rcases e12 G with r1_4|b1_4
              · rcases e57 G with r8_11|b8_11
                · exact Or.inl (fast9 123514673928225 0 1 4 5 9 8 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_3 G) (r3_0 G r0_3))
                · rcases e46 G with r5_10|b5_10
                  · rcases e55 G with r7_11|b7_11
                    · exact Or.inl (fast9 131943099466785 0 1 4 2 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                    · rcases e44 G with r5_8|b5_8
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 517100209185 0 1 4 2 6 7 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_6 (r6_7 G) r7_9 (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 131942562596385 0 1 4 7 6 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) (r6_2 G r2_6) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                          · rcases e28 G with r3_4|b3_4
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 106068521993505 0 1 4 3 2 11 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_0 G r0_5))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 148434180064545 0 1 4 3 2 6 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_6 r6_10 (r10_11 G) (r11_5 G r5_11) (r5_0 G r0_5))
                                · rcases e24 G with r2_8|b2_8
                                  · rcases e25 G with r2_9|b2_9
                                    · rcases e18 G with r1_10|b1_10
                                      · exact Or.inl (fast9 3732331398945 0 1 10 5 8 9 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_4 (r4_0 G r0_4))
                                      · rcases e40 G with r4_10|b4_10
                                        · exact Or.inl (fast9 4904858130465 0 1 4 10 5 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                        · rcases e10 G with r1_2|b1_2
                                          · rcases e5 G with r0_7|b0_7
                                            · exact Or.inl (fast9 436346226465 0 1 4 5 8 9 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) r2_6 (r6_7 G) (r7_0 G r0_7))
                                            · rcases e26 G with r2_10|b2_10
                                              · rcases e38 G with r4_8|b4_8
                                                · exact Or.inl (fast9 92874379690785 0 1 2 10 11 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_5 G r5_11) r5_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                                · exact Or.inr (fast10 74394857132065 0 1 10 11 3 7 6 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_3 G b3_11) b3_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_0 G b0_9))
                                              · exact Or.inr (fast10 146961768412705 0 1 7 6 10 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 149161261810465 0 1 2 3 7 4 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_4 G b4_7) b4_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 130443609409825 0 1 8 7 6 10 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 111777396324385 0 1 7 6 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_10 (b10_11 G) (b11_3 G b3_11) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 132668117573665 0 1 7 6 4 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 151351231578145 0 1 7 6 4 5 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                  · exact Or.inr (fast10 149160798257185 0 1 7 6 4 5 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 132668654313505 0 1 4 6 7 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 132668123840545 0 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · exact Or.inr (fast10 132668117247265 0 1 7 6 2 3 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
  · rcases e38 G with r4_8|b4_8
    · rcases e46 G with r5_10|b5_10
      · rcases e41 G with r4_11|b4_11
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 141033844860705 0 1 5 9 8 3 2 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_0 G r0_4))
          · rcases e29 G with r3_5|b3_5
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 132164743398945 0 1 9 8 4 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
              · rcases e47 G with r5_11|b5_11
                · rcases e18 G with r1_10|b1_10
                  · exact Or.inl (fast9 74247109477665 0 1 10 11 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_2 G r2_11) r2_4 r4_8 (r8_9 G) (r9_5 G r5_9) (r5_0 G r0_5))
                  · rcases e44 G with r5_8|b5_8
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 141098269370145 0 1 5 8 9 3 2 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_0 G r0_4))
                      · rcases e40 G with r4_10|b4_10
                        · exact Or.inl (fast9 148730426034465 0 1 5 9 8 4 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 516842652705 0 1 5 2 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_2 G r2_5) r2_7 (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                            · rcases e42 G with r5_6|b5_6
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 517010441505 0 1 5 3 2 7 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_0 G r0_4))
                                · exact Or.inr (fast10 167414973571105 0 1 8 9 7 6 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                              · exact Or.inr (fast10 8350294515745 0 1 7 6 5 4 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
                          · exact Or.inr (fast10 5787586308385 0 1 8 9 10 4 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 167156711268385 0 1 7 6 4 5 8 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))
                · exact Or.inr (fast10 131980929114145 0 1 7 6 4 5 11 10 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_3 G b3_8) (b3_0 G b0_3))
            · exact Or.inr (fast10 132603413028880 1 7 6 4 5 3 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) b3_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
        · exact Or.inr (fast10 111340987850785 0 1 8 9 10 11 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
      · exact Or.inr (fast10 5787877875745 0 1 8 9 10 5 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
    · exact Or.inr (fast10 167633446346785 0 1 7 6 4 8 9 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_3 G b3_11) (b3_0 G b0_3))

theorem b910_333 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (r5_9 : G.red 5 9) (b1_7 : G.blue 1 7) (b3_11 : G.blue 3 11) (b1_8 : G.blue 1 8) (r2_5 : G.red 2 5) (b3_7 : G.blue 3 7) (r0_5 : G.red 0 5) (b9_10 : G.blue 9 10) (r0_4 : G.red 0 4) (r2_4 : G.red 2 4) (_r1_5 : G.red 1 5) (b2_11 : G.blue 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · rcases e4 G with r0_6|b0_6
    · rcases e12 G with r1_4|b1_4
      · rcases e52 G with r7_8|b7_8
        · exact Or.inl (fast9 444685550625 0 1 4 2 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_5 r5_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
        · rcases e46 G with r5_10|b5_10
          · rcases e28 G with r3_4|b3_4
            · rcases e55 G with r7_11|b7_11
              · exact Or.inl (fast9 129744675996705 0 1 4 2 5 10 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · rcases e57 G with r8_11|b8_11
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 132310772170785 0 1 4 3 9 8 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_9 (r9_8 G) r8_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 92865791461665 0 1 4 10 11 8 9 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_5 G r5_9) (r5_2 G r2_5) (r2_0 G r0_2))
                    · exact Or.inr (fast10 111712686868240 1 7 6 4 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                · rcases e44 G with r5_8|b5_8
                  · rcases e53 G with r7_9|b7_9
                    · exact Or.inl (fast9 483341325345 0 1 4 2 3 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                    · rcases e59 G with r9_11|b9_11
                      · rcases e54 G with r7_10|b7_10
                        · exact Or.inl (fast9 7698886382625 0 1 4 2 3 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                        · rcases e34 G with r3_10|b3_10
                          · exact Or.inl (fast9 130292137546785 0 1 4 2 3 10 11 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_5 G r5_9) (r5_0 G r0_5))
                          · rcases e8 G with r0_10|b0_10
                            · exact Or.inl (fast9 151114135852065 0 1 4 2 3 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 579978089505 0 1 4 2 3 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                              · exact Or.inr (fast10 134510658230305 0 1 7 6 9 8 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_9 (b9_8 G) b8_11 (b11_2 G b2_11) (b2_3 G) b3_10 (b10_0 G b0_10))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e54 G with r7_10|b7_10
                          · exact Or.inl (fast9 7698886382625 0 1 4 2 3 5 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_10 (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 579978089505 0 1 4 2 3 5 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_6 G r6_9) (r6_0 G r0_6))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e23 G with r2_7|b2_7
                                · exact Or.inl (fast9 150633939620865 0 6 7 2 3 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_2 G r2_7) (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e43 G with r5_7|b5_7
                                  · rcases e51 G with r6_11|b6_11
                                    · exact Or.inl (fast9 148434227254305 0 1 4 2 3 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                                    · rcases e7 G with r0_9|b0_9
                                      · rcases e48 G with r6_8|b6_8
                                        · exact Or.inl (fast9 515553580065 0 1 4 2 3 5 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) (r8_6 G r6_8) (r6_0 G r0_6))
                                        · rcases e1 G with r0_3|b0_3
                                          · rcases e41 G with r4_11|b4_11
                                            · exact Or.inl (fast9 94560306082305 0 2 3 4 11 10 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_5 G r5_10) r5_7 (r7_6 G) (r6_0 G r0_6))
                                            · rcases e24 G with r2_8|b2_8
                                              · exact Or.inl (fast9 436097713185 0 1 4 2 8 9 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_8 (r8_9 G) (r9_5 G r5_9) r5_7 (r7_6 G) (r6_0 G r0_6))
                                              · rcases e9 G with r0_11|b0_11
                                                · rcases e32 G with r3_8|b3_8
                                                  · exact Or.inl (fast9 28075840545 0 1 4 2 3 8 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_8 (r8_5 G r5_8) r5_7 (r7_6 G) (r6_0 G r0_6))
                                                  · rcases e40 G with r4_10|b4_10
                                                    · exact Or.inl (fast9 111052980498945 0 2 3 4 10 11 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 r4_10 (r10_11 G) (r11_5 G r5_11) r5_7 (r7_6 G) (r6_0 G r0_6))
                                                    · rcases e42 G with r5_6|b5_6
                                                      · rcases e10 G with r1_2|b1_2
                                                        · rcases e37 G with r4_7|b4_7
                                                          · exact Or.inl (fast9 654453326625 0 1 2 3 4 7 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 r4_7 (r7_5 G r5_7) r5_8 (r8_9 G) (r9_0 G r0_9))
                                                          · rcases e5 G with r0_7|b0_7
                                                            · rcases e50 G with r6_10|b6_10
                                                              · exact Or.inl (fast9 167125891498785 0 1 2 3 4 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_6 r6_10 (r10_11 G) (r11_0 G r0_11))
                                                              · rcases e6 G with r0_8|b0_8
                                                                · rcases e33 G with r3_9|b3_9
                                                                  · exact Or.inl (fast9 371924681505 0 1 2 3 9 8 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_9 (r9_8 G) (r8_5 G r5_8) r5_6 (r6_7 G) (r7_0 G r0_7))
                                                                  · exact Or.inr (fast10 111712686868240 1 7 6 4 10 11 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_9 (b9_8 G) (b8_1 G b1_8))
                                                                · exact Or.inr (fast10 113912062170145 0 1 7 2 3 11 10 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_2 G b2_7) (b2_3 G) b3_11 (b11_10 G) (b10_6 G b6_10) b6_9 (b9_8 G) (b8_0 G b0_8))
                                                            · exact Or.inr (fast10 113265418458145 0 1 8 2 3 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
                                                        · exact Or.inr (fast10 149096652747280 1 2 3 7 6 4 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_1 G b1_8))
                                                      · exact Or.inr (fast10 129785913514000 1 7 6 5 4 10 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_8 (b8_1 G b1_8))
                                                · exact Or.inr (fast10 186381833884705 0 1 8 2 3 7 6 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                                          · exact Or.inr (fast10 148868733905185 0 1 7 6 8 9 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                                      · exact Or.inr (fast10 93061354911265 0 1 8 10 11 2 3 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 186333771669760 2 3 7 5 4 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                              · exact Or.inr (fast10 169614248015905 0 1 8 9 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 7249912349985 0 1 4 3 2 10 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) (r3_2 G) r2_10 (r10_5 G r5_10) r5_8 (r8_9 G) (r9_0 G r0_9))
                            · exact Or.inr (fast10 132668123840545 0 1 7 6 4 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 134794132660480 2 3 7 6 4 5 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_8 G b8_11) (b8_9 G) b9_10 (b10_2 G b2_10))
                  · exact Or.inr (fast10 186398164721920 2 3 7 6 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
            · exact Or.inr (fast10 132603407783440 1 7 6 4 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
          · rcases e33 G with r3_9|b3_9
            · rcases e57 G with r8_11|b8_11
              · rcases e18 G with r1_10|b1_10
                · exact Or.inl (fast9 74101071378465 0 1 10 11 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_4 (r4_0 G r0_4))
                · rcases e39 G with r4_9|b4_9
                  · rcases e1 G with r0_3|b0_3
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 111630495224865 0 1 4 2 10 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                      · rcases e34 G with r3_10|b3_10
                        · exact Or.inl (fast9 132310766948385 0 1 4 5 9 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_9 (r9_8 G) r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158845076984865 0 1 4 2 3 5 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 183619320911905 0 1 7 6 4 5 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_11 (b11_0 G b0_11))
                    · exact Or.inr (fast10 148434948827425 0 1 7 6 4 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 95219969700880 1 7 3 2 11 10 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_9 (b9_8 G) (b8_1 G b1_8))
              · exact Or.inr (fast10 184207731400960 2 3 7 6 4 5 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_2 G b2_11))
            · exact Or.inr (fast10 130404389781520 1 7 6 4 5 10 11 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_3 G b3_11) b3_9 (b9_8 G) (b8_1 G b1_8))
      · exact Or.inr (fast10 132603944523280 1 4 6 7 3 2 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
    · exact Or.inr (fast10 111341020940065 0 1 8 9 10 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
  · exact Or.inr (fast10 150676635412240 1 7 6 4 5 3 2 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_1 G b1_8))

theorem b910_334 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (r5_6 : G.red 5 6) (b3_4 : G.blue 3 4) (b0_4 : G.blue 0 4) (r2_11 : G.red 2 11) (b4_10 : G.blue 4 10) (r4_8 : G.red 4 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · exact Or.inl (fast9 580698638625 0 1 7 6 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
  · rcases e33 G with r3_9|b3_9
    · exact Or.inl (fast9 158837072298000 1 7 6 5 4 8 9 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_1 G r1_11))
    · rcases e51 G with r6_11|b6_11
      · rcases e7 G with r0_9|b0_9
        · exact Or.inl (fast9 71022475149345 0 1 7 11 6 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
        · rcases e32 G with r3_8|b3_8
          · exact Or.inl (fast9 30942857505 0 1 7 6 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
          · rcases e54 G with r7_10|b7_10
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 140960950716705 0 1 9 8 4 5 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
              · rcases e6 G with r0_8|b0_8
                · exact Or.inl (fast9 92398545272865 0 1 7 10 11 6 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_0 G r0_8))
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 129743784544545 0 1 5 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e59 G with r9_11|b9_11
                    · rcases e23 G with r2_7|b2_7
                      · exact Or.inl (fast9 53075468755200 2 3 11 9 8 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) (r7_2 G r2_7))
                      · exact Or.inr (fast10 727547414305 0 1 5 4 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 151157082445345 0 1 5 4 3 2 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 140768431180065 0 1 7 6 5 4 8 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 r8_11 (r11_2 G r2_11) (r2_0 G r0_2))
              · exact Or.inr (fast10 76568120008960 2 3 8 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9))
      · rcases e16 G with r1_8|b1_8
        · exact Or.inl (fast9 140752358476065 0 1 8 4 5 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_4 G r4_8) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
        · rcases e5 G with r0_7|b0_7
          · rcases e8 G with r0_10|b0_10
            · rcases e43 G with r5_7|b5_7
              · rcases e31 G with r3_7|b3_7
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 10476303286305 0 1 7 6 5 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                  · rcases e24 G with r2_8|b2_8
                    · exact Or.inl (fast9 150659672639265 0 1 7 5 4 8 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_2 G r2_8) r2_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e14 G with r1_6|b1_6
                      · exact Or.inl (fast9 150634489734945 0 1 6 5 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_5 G r5_6) r5_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                      · exact Or.inr (fast10 76373159483425 0 1 6 11 10 8 9 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 (b4_0 G b0_4))
                · exact Or.inr (fast10 150922584543265 0 1 8 9 3 7 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
              · exact Or.inr (fast10 150922589765665 0 1 8 9 5 7 6 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
            · exact Or.inr (fast10 169612688188705 0 1 8 9 2 3 4 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_4 b4_6 b6_11 (b11_10 G) (b10_0 G b0_10))
          · exact Or.inr (fast10 148724668321825 0 1 8 9 3 4 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) b3_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))

theorem b910_335 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (r5_6 : G.red 5 6) (b3_4 : G.blue 3 4) (b0_4 : G.blue 0 4) (r2_11 : G.red 2 11) (b4_10 : G.blue 4 10) (_b4_8 : G.blue 4 8) (r4_9 : G.red 4 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e24 G with r2_8|b2_8
  · exact Or.inl (fast9 516274129185 0 1 7 6 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
  · rcases e11 G with r1_3|b1_3
    · rcases e7 G with r0_9|b0_9
      · exact Or.inl (fast9 70988670185505 0 1 3 11 7 6 5 4 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_0 G r0_9))
      · rcases e31 G with r3_7|b3_7
        · rcases e6 G with r0_8|b0_8
          · exact Or.inl (fast9 589574909985 0 1 3 7 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 167607681818640 1 3 7 6 5 4 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 r9_10 (r10_11 G) (r11_1 G r1_11))
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 158845948534800 1 3 7 6 5 4 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_1 G r1_11))
              · rcases e13 G with r1_5|b1_5
                · rcases e54 G with r7_10|b7_10
                  · exact Or.inl (fast9 129743784544545 0 1 5 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 208143681825 0 1 9 4 5 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 167376859758625 0 1 9 5 4 6 7 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                · exact Or.inr (fast10 151350355973665 0 1 5 4 3 2 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
        · rcases e13 G with r1_5|b1_5
          · rcases e51 G with r6_11|b6_11
            · rcases e9 G with r0_11|b0_11
              · rcases e32 G with r3_8|b3_8
                · exact Or.inl (fast9 158690593615905 0 1 3 8 9 4 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_6 r6_11 (r11_0 G r0_11))
                · rcases e6 G with r0_8|b0_8
                  · exact Or.inl (fast9 70957245345825 0 1 3 11 6 5 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e18 G with r1_10|b1_10
                    · rcases e33 G with r3_9|b3_9
                      · exact Or.inl (fast9 158606823862305 0 1 3 9 4 5 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_4 G r4_9) (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 158673413747745 0 1 3 2 9 4 5 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) r5_6 r6_11 (r11_0 G r0_11))
                        · rcases e57 G with r8_11|b8_11
                          · exact Or.inl (fast9 123514672941345 0 1 5 4 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 129743784544545 0 1 5 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 76568120008960 2 3 8 11 10 7 6 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_2 G b2_9))
                    · exact Or.inr (fast10 4026079148065 0 1 10 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 185969517548545 0 9 8 2 3 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_0 G b0_11))
            · exact Or.inr (fast10 74394823194625 0 4 10 11 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 727547410465 0 1 5 4 6 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
    · rcases e59 G with r9_11|b9_11
      · exact Or.inl (fast9 141219402746145 0 1 7 6 5 4 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_9 r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
      · exact Or.inr (fast10 130313612833825 0 1 3 2 8 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))

theorem b910_336 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (r5_6 : G.red 5 6) (b3_4 : G.blue 3 4) (b0_4 : G.blue 0 4) (r2_11 : G.red 2 11) (b4_10 : G.blue 4 10) (b4_8 : G.blue 4 8) (b4_9 : G.blue 4 9) (r1_3 : G.red 1 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e20 G with r2_4|b2_4
  · exact Or.inl (fast9 70370194897185 0 1 3 11 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
  · rcases e31 G with r3_7|b3_7
    · rcases e41 G with r4_11|b4_11
      · exact Or.inl (fast9 140738652748065 0 1 3 7 6 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
      · rcases e46 G with r5_10|b5_10
        · exact Or.inl (fast9 148435233683745 0 1 3 7 6 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
        · rcases e12 G with r1_4|b1_4
          · exact Or.inl (fast9 140739187276065 0 1 4 5 6 7 3 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_2 G r2_11) (r2_0 G r0_2))
          · rcases e52 G with r7_8|b7_8
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 148868935203105 0 1 3 7 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
              · rcases e51 G with r6_11|b6_11
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 88615744975905 0 1 3 2 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e32 G with r3_8|b3_8
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 141100245334305 0 1 3 8 9 6 7 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_2 G r2_11) (r2_0 G r0_2))
                      · rcases e25 G with r2_9|b2_9
                        · exact Or.inl (fast9 70950259276065 0 1 3 11 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e13 G with r1_5|b1_5
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 129743784544545 0 1 5 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 70400506628385 0 1 5 11 6 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 148435482208545 0 1 5 6 7 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                · rcases e14 G with r1_6|b1_6
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 105593183438625 0 1 5 6 7 11 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_0 G r0_8))
                                      · exact Or.inr (fast10 7260508214305 0 1 4 2 3 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                                    · exact Or.inr (fast10 8386081276705 0 1 2 3 4 5 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 113936948300065 0 1 6 4 5 11 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_9 (b9_0 G b0_9))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 148452692474145 0 1 3 8 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_7 G r7_8) (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e23 G with r2_7|b2_7
                                · rcases e53 G with r7_9|b7_9
                                  · exact Or.inl (fast9 141099993676065 0 1 3 8 9 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) (r7_6 G) r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                  · rcases e26 G with r2_10|b2_10
                                    · exact Or.inl (fast9 131960018057505 0 1 3 8 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 8386329728545 0 1 5 4 3 2 10 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 9523670762785 0 1 4 3 2 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 9241310217505 0 1 4 3 2 9 8 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 111052623743265 0 1 5 6 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 93084829779745 0 1 5 10 11 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e5 G with r0_7|b0_7
                          · rcases e13 G with r1_5|b1_5
                            · rcases e54 G with r7_10|b7_10
                              · exact Or.inl (fast9 129743784544545 0 1 5 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                              · rcases e22 G with r2_6|b2_6
                                · rcases e59 G with r9_11|b9_11
                                  · exact Or.inl (fast9 106071012160545 0 1 3 2 6 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 r6_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                  · rcases e10 G with r1_2|b1_2
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 141035569166625 0 1 3 9 8 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                      · rcases e14 G with r1_6|b1_6
                                        · rcases e4 G with r0_6|b0_6
                                          · rcases e37 G with r4_7|b4_7
                                            · exact Or.inl (fast9 87963454685985 0 1 2 3 11 6 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_5 G r5_6) (r5_4 G) r4_7 (r7_0 G r0_7))
                                            · rcases e49 G with r6_9|b6_9
                                              · exact Or.inl (fast9 88478842897185 0 1 2 3 11 6 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) r6_9 (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                              · rcases e18 G with r1_10|b1_10
                                                · exact Or.inl (fast9 75868859806305 0 2 3 11 10 1 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                                                · exact Or.inr (fast10 4025794070305 0 1 10 6 7 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_6 G b6_10) (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                          · exact Or.inr (fast10 9305483072545 0 1 4 2 3 8 9 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                                        · exact Or.inr (fast10 6224532113185 0 1 6 7 10 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_4 G b4_10) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 9523922551585 0 1 2 3 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 9523922421025 0 1 4 3 2 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 93084829779745 0 1 5 10 11 4 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 9305734730785 0 1 4 2 3 8 9 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 9523670762785 0 1 4 3 2 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · rcases e33 G with r3_9|b3_9
                  · rcases e16 G with r1_8|b1_8
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 123435363620385 0 1 8 9 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e25 G with r2_9|b2_9
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 111601302665505 0 1 7 6 10 11 3 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) r3_9 (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 508218607905 0 1 5 6 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                            · rcases e5 G with r0_7|b0_7
                              · rcases e54 G with r7_10|b7_10
                                · exact Or.inl (fast9 148732033120545 0 1 3 9 8 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                · exact Or.inr (fast10 132240335306785 0 1 5 9 8 4 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 148806276677665 0 1 4 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 167568317039905 0 1 4 3 2 9 8 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 53221238264865 0 1 11 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 132239358703905 0 1 3 9 8 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                          · exact Or.inr (fast10 167413698357025 0 1 8 9 4 3 2 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                        · exact Or.inr (fast10 290352166945 0 1 8 9 5 4 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e5 G with r0_7|b0_7
                      · rcases e6 G with r0_8|b0_8
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 88551068808225 0 1 3 2 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 52817484072225 0 1 11 3 2 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_6 (r6_7 G) r7_8 (r8_0 G r0_8))
                            · rcases e8 G with r0_10|b0_10
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 150642555381585 0 8 7 6 1 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_8 (r8_7 G r7_8) (r7_6 G) (r6_1 G r1_6) r1_3 (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 76373159479585 0 1 6 11 10 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_0 G b0_4))
                              · exact Or.inr (fast10 169805965649185 0 1 4 5 2 3 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_6 G b6_9) b6_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 73669836559905 0 1 10 11 3 2 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_6 (r6_7 G) (r7_0 G r0_7))
                            · exact Or.inr (fast10 76527733802785 0 1 4 11 10 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 74328788338465 0 1 10 11 6 4 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 148849222177825 0 1 4 2 3 9 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                    · exact Or.inr (fast10 148806276686080 2 3 4 5 9 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_2 G b2_7))
            · rcases e8 G with r0_10|b0_10
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 150634505463585 0 1 5 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e7 G with r0_9|b0_9
                  · rcases e22 G with r2_6|b2_6
                    · rcases e48 G with r6_8|b6_8
                      · exact Or.inl (fast9 88615493317665 0 1 3 2 11 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e44 G with r5_8|b5_8
                        · exact Or.inl (fast9 71023029399585 0 1 3 11 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_5 G r5_6) r5_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e24 G with r2_8|b2_8
                          · exact Or.inl (fast9 71023022061345 0 1 3 11 7 6 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) r2_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 150771404399985 0 9 7 6 2 3 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_7 G r7_9) (r7_6 G) (r6_2 G r2_6) (r2_3 G) (r3_1 G r1_3) r1_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e9 G with r0_11|b0_11
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 123799831852065 0 1 3 2 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                · exact Or.inr (fast10 92868085153825 0 1 5 10 11 8 9 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                              · exact Or.inr (fast10 186324279837985 0 1 4 3 2 8 9 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 298084636705 0 1 5 9 8 7 6 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_0 G b0_4))
                  · exact Or.inr (fast10 93087094669345 0 1 5 10 11 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
              · rcases e14 G with r1_6|b1_6
                · rcases e59 G with r9_11|b9_11
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 141245418592545 0 1 6 7 3 8 9 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e50 G with r6_10|b6_10
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 76074440493345 0 1 9 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 113250646639905 0 1 7 3 2 11 10 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_6 G r6_10) (r6_5 G r5_6) (r5_0 G r0_5))
                          · exact Or.inr (fast10 150856442271265 0 1 9 8 3 2 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e7 G with r0_9|b0_9
                          · rcases e21 G with r2_5|b2_5
                            · exact Or.inl (fast9 141357948613665 0 1 3 2 5 6 7 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_6 (r6_7 G) r7_11 (r11_9 G r9_11) (r9_0 G r0_9))
                            · exact Or.inr (fast10 11027483944225 0 1 4 5 2 3 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e13 G with r1_5|b1_5
                              · rcases e26 G with r2_10|b2_10
                                · exact Or.inl (fast9 131942807791905 0 1 5 6 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                · exact Or.inr (fast10 7325184378145 0 1 4 3 2 10 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                              · exact Or.inr (fast10 11027482961185 0 1 5 4 2 3 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 9523670762785 0 1 4 3 2 7 6 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 11439796732705 0 1 2 3 4 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 b4_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e22 G with r2_6|b2_6
                      · rcases e32 G with r3_8|b3_8
                        · rcases e58 G with r9_10|b9_10
                          · exact Or.inl (fast9 148867911797025 0 1 6 3 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_3 G r3_6) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e7 G with r0_9|b0_9
                            · exact Or.inl (fast9 88614889354785 0 1 6 7 11 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_2 G r2_11) (r2_3 G) r3_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e50 G with r6_10|b6_10
                              · rcases e13 G with r1_5|b1_5
                                · exact Or.inl (fast9 111052623743265 0 1 5 6 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 169906309169185 0 1 5 4 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 88541874907425 0 1 6 7 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · exact Or.inr (fast10 11439796602145 0 1 4 3 2 9 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e16 G with r1_8|b1_8
                            · rcases e58 G with r9_10|b9_10
                              · exact Or.inl (fast9 111338571462945 0 1 8 9 10 11 3 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_2 G r2_6) (r2_0 G r0_2))
                              · rcases e50 G with r6_10|b6_10
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 111639957350160 1 3 7 6 10 11 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) r2_9 (r9_8 G) (r8_1 G r1_8))
                                  · exact Or.inr (fast10 167827012460800 2 3 8 7 6 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                                · exact Or.inr (fast10 130306180522240 2 3 8 7 6 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                            · exact Or.inr (fast10 169887439144225 0 1 8 3 2 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                          · exact Or.inr (fast10 169896029078305 0 1 2 3 8 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 169906305958945 0 1 4 2 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 169906305974305 0 1 4 3 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) b3_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                · exact Or.inr (fast10 169759714312225 0 1 6 7 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
    · rcases e4 G with r0_6|b0_6
      · rcases e18 G with r1_10|b1_10
        · rcases e41 G with r4_11|b4_11
          · exact Or.inl (fast9 123146180397345 0 1 7 6 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e21 G with r2_5|b2_5
            · rcases e37 G with r4_7|b4_7
              · exact Or.inl (fast9 87962700690465 0 1 3 2 11 7 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) r5_6 (r6_0 G r0_6))
              · rcases e17 G with r1_9|b1_9
                · rcases e58 G with r9_10|b9_10
                  · exact Or.inl (fast9 92565294573345 0 1 9 10 11 3 2 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_6 (r6_0 G r0_6))
                  · rcases e48 G with r6_8|b6_8
                    · exact Or.inl (fast9 123370335144225 0 1 9 8 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 88184427931425 0 1 9 8 11 3 2 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_6 (r6_0 G r0_6))
                      · exact Or.inr (fast10 113821810827520 2 3 7 6 8 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150635077973025 0 1 3 2 5 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 r5_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e48 G with r6_8|b6_8
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 70950007617825 0 1 3 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · exact Or.inr (fast10 169532677706785 0 1 9 2 3 7 6 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 11220149696545 0 1 9 8 6 7 3 2 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 113903415927040 2 3 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
        · rcases e25 G with r2_9|b2_9
          · rcases e48 G with r6_8|b6_8
            · exact Or.inl (fast9 70950007617825 0 1 3 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
            · rcases e57 G with r8_11|b8_11
              · exact Or.inl (fast9 123516967990305 0 1 3 2 9 8 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (fast10 73690734299425 0 1 10 11 8 6 7 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_0 G b0_4))
          · exact Or.inr (fast10 3661611300385 0 1 10 8 9 2 3 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
      · rcases e18 G with r1_10|b1_10
        · rcases e26 G with r2_10|b2_10
          · rcases e9 G with r0_11|b0_11
            · rcases e16 G with r1_8|b1_8
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 123434759653665 0 1 8 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e47 G with r5_11|b5_11
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 115449598605345 0 1 7 6 5 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 11584373409025 0 6 7 3 2 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 148804319453440 2 3 7 6 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_2 G b2_4))
              · exact Or.inr (fast10 290352170785 0 1 8 9 5 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 186333700441345 0 6 7 3 2 4 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 6896009512705 0 4 5 9 8 10 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 3661896255265 0 1 10 8 9 4 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))

theorem b910_337 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (_r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (r5_6 : G.red 5 6) (b3_4 : G.blue 3 4) (b0_4 : G.blue 0 4) (r2_11 : G.red 2 11) (b4_10 : G.blue 4 10) (b4_8 : G.blue 4 8) (b4_9 : G.blue 4 9) (b1_3 : G.blue 1 3) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e54 G with r7_10|b7_10
  · rcases e22 G with r2_6|b2_6
    · rcases e12 G with r1_4|b1_4
      · exact Or.inl (fast9 148435768641825 0 1 4 5 6 7 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
      · rcases e24 G with r2_8|b2_8
        · rcases e7 G with r0_9|b0_9
          · exact Or.inl (fast9 93012617094945 0 1 7 10 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
          · rcases e31 G with r3_7|b3_7
            · rcases e58 G with r9_10|b9_10
              · exact Or.inl (fast9 95074201389345 0 1 7 3 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 123146180397345 0 1 7 6 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 53293397068065 0 1 11 3 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e21 G with r2_5|b2_5
                      · rcases e4 G with r0_6|b0_6
                        · exact Or.inl (fast9 92359941449505 0 1 7 10 11 3 2 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_5 r5_6 (r6_0 G r0_6))
                        · rcases e20 G with r2_4|b2_4
                          · exact Or.inl (fast9 52778008856865 0 1 11 3 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                          · exact Or.inr (fast10 113902700803105 0 1 3 2 4 11 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                      · exact Or.inr (fast10 132667250455585 0 1 3 2 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 9523385807905 0 1 3 2 7 6 4 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · rcases e51 G with r6_11|b6_11
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 92875278780705 0 1 7 10 11 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_6 G r6_11) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                · rcases e41 G with r4_11|b4_11
                  · exact Or.inl (fast9 123146180397345 0 1 7 6 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 132668402839585 0 1 3 7 6 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 113938060029985 0 1 3 7 6 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
        · rcases e59 G with r9_11|b9_11
          · rcases e4 G with r0_6|b0_6
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 92802163706145 0 1 7 10 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e43 G with r5_7|b5_7
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 123579903543585 0 1 7 5 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 92359941883425 0 1 7 10 11 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_2 G r2_11) r2_4 (r4_5 G) r5_6 (r6_0 G r0_6))
                    · rcases e31 G with r3_7|b3_7
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 105554081432865 0 1 7 3 2 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_6 (r6_0 G r0_6))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150633986422305 0 1 7 5 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 169758590252065 0 1 3 2 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150633986422305 0 1 7 5 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 11584692170785 0 1 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 436098184225 0 1 3 2 8 9 5 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_7 (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
            · rcases e53 G with r7_9|b7_9
              · rcases e50 G with r6_10|b6_10
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 129743265499425 0 1 7 5 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 436384248865 0 1 3 2 8 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 10329571996705 0 1 3 2 8 9 5 4 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_6 G b6_10) (b6_0 G b0_6))
              · exact Or.inr (fast10 573822088225 0 1 3 2 8 4 5 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 130313612833825 0 1 3 2 8 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
    · rcases e8 G with r0_10|b0_10
      · rcases e52 G with r7_8|b7_8
        · rcases e51 G with r6_11|b6_11
          · rcases e33 G with r3_9|b3_9
            · exact Or.inl (fast9 150994675590945 0 1 7 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e20 G with r2_4|b2_4
              · exact Or.inl (fast9 150633971058465 0 1 7 6 5 4 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e53 G with r7_9|b7_9
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 150930251081505 0 1 7 9 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e50 G with r6_10|b6_10
                    · rcases e43 G with r5_7|b5_7
                      · exact Or.inl (fast9 129743265499425 0 1 7 5 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_6 r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 590113027105 0 1 3 2 6 7 5 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_4 G b4_8) (b4_0 G b0_4))
                    · exact Or.inr (fast10 7176984343585 0 1 3 2 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                · exact Or.inr (fast10 10412695893025 0 1 3 2 6 7 9 8 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_0 G b0_4))
          · exact Or.inr (fast10 113902617244705 0 1 3 2 6 11 10 8 9 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_0 G b0_4))
        · exact Or.inr (fast10 581525189665 0 1 3 2 6 7 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
      · exact Or.inr (fast10 11583618429985 0 1 3 2 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
  · rcases e25 G with r2_9|b2_9
    · rcases e30 G with r3_6|b3_6
      · rcases e57 G with r8_11|b8_11
        · exact Or.inl (fast9 106133809289505 0 1 7 6 3 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
        · rcases e7 G with r0_9|b0_9
          · rcases e24 G with r2_8|b2_8
            · exact Or.inl (fast9 106206823733025 0 1 7 6 3 11 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_2 G r2_11) r2_8 (r8_9 G) (r9_0 G r0_9))
            · exact Or.inr (fast10 113273471644705 0 1 3 2 8 11 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 b8_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
          · exact Or.inr (fast10 149161613996065 0 1 3 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_4 b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 7178309742625 0 1 3 6 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
    · exact Or.inr (fast10 8068247729185 0 1 3 2 9 8 10 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))

theorem b910_338 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (r5_6 : G.red 5 6) (b3_4 : G.blue 3 4) (b0_4 : G.blue 0 4) (b2_11 : G.blue 2 11) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e31 G with r3_7|b3_7
  · rcases e13 G with r1_5|b1_5
    · rcases e40 G with r4_10|b4_10
      · exact Or.inl (fast9 111052556896545 0 1 5 4 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
      · rcases e52 G with r7_8|b7_8
        · rcases e39 G with r4_9|b4_9
          · exact Or.inl (fast9 371249678625 0 1 5 4 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 130103954671905 0 1 7 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e16 G with r1_8|b1_8
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 52778008856865 0 1 11 3 7 6 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                · rcases e38 G with r4_8|b4_8
                  · exact Or.inl (fast9 123168391203105 0 1 5 4 8 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e30 G with r3_6|b3_6
                    · rcases e41 G with r4_11|b4_11
                      · exact Or.inl (fast9 87962661718305 0 1 5 4 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 92360707967265 0 1 5 10 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 371316525345 0 1 5 6 9 8 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 129743784544545 0 1 5 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 106207360594545 0 2 3 6 7 11 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_1 G r1_11) r1_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e11 G with r1_3|b1_3
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e12 G with r1_4|b1_4
                                    · exact Or.inl (fast9 123147001235745 0 1 4 5 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_6 (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 113939191121185 0 1 4 3 2 11 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 8386081276705 0 1 2 3 4 5 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                                · exact Or.inr (fast10 8386081272865 0 1 3 2 4 5 10 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_7 G b7_10) (b7_6 G) b6_9 (b9_0 G b0_9))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 129743784544545 0 1 5 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 653998961265 0 2 3 7 6 5 1 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_6 G) (r6_5 G r5_6) (r5_1 G r1_5) r1_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e14 G with r1_6|b1_6
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 123172484581665 0 1 5 6 7 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 (r6_7 G) r7_8 r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 149161613869825 0 4 2 3 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_2 G b2_4) (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_0 G b0_9))
                          · exact Or.inr (fast10 113936952739105 0 1 6 3 2 11 10 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_9 (b9_0 G b0_9))
              · rcases e4 G with r0_6|b0_6
                · rcases e29 G with r3_5|b3_5
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 129743249770785 0 1 7 6 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_5 G r5_6) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 130030140823585 0 1 8 9 5 10 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_0 G b0_4))
                  · exact Or.inr (fast10 150920861738785 0 1 8 9 5 3 2 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_0 G b0_4))
                · exact Or.inr (fast10 111338605610785 0 1 8 9 10 11 2 3 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 b4_6 (b6_0 G b0_6))
        · rcases e50 G with r6_10|b6_10
          · exact Or.inl (fast9 111052623743265 0 1 5 6 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_6 r6_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 186188849946880 2 3 4 5 9 8 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11))
    · exact Or.inr (fast10 130038728661025 0 1 5 9 8 10 11 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_4 (b4_0 G b0_4))
  · exact Or.inr (fast10 186333740212480 2 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))

theorem b910_339 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (b5_6 : G.blue 5 6) (r3_7 : G.red 3 7) (r9_10 : G.red 9 10) (b6_8 : G.blue 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · exact Or.inl (fast9 130086841911585 0 1 7 6 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
  · rcases e6 G with r0_8|b0_8
    · exact Or.inl (fast9 113839181935185 0 2 3 7 1 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
    · rcases e24 G with r2_8|b2_8
      · exact Or.inl (fast9 95074201389345 0 1 7 3 11 10 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
      · rcases e12 G with r1_4|b1_4
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 130105568559120 1 4 5 8 9 10 11 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_1 G r1_7))
          · rcases e38 G with r4_8|b4_8
            · exact Or.inl (fast9 130103149562145 0 1 4 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e54 G with r7_10|b7_10
              · rcases e46 G with r5_10|b5_10
                · exact Or.inl (fast9 128644475488545 0 1 4 5 10 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_7 G r7_10) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 76309489289505 0 1 7 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                  · rcases e37 G with r4_7|b4_7
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 128932233906465 0 1 8 9 10 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_7 G r7_10) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e53 G with r7_9|b7_9
                        · exact Or.inl (fast9 130087043434785 0 1 4 7 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 r7_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e8 G with r0_10|b0_10
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 150634825469985 0 1 4 5 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 150634976470305 0 1 4 5 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 127750950127905 0 1 9 10 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_7 G r7_10) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 250273503265 0 1 9 7 6 4 5 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_0 G b0_8))
                            · rcases e47 G with r5_11|b5_11
                              · exact Or.inl (fast9 87962914359585 0 1 4 5 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 169614005174305 0 1 8 9 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 111051758121585 0 2 3 7 10 11 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_1 G r1_11) r1_4 (r4_5 G) (r5_0 G r0_5))
                            · rcases e29 G with r3_5|b3_5
                              · exact Or.inl (fast9 57175954589985 0 1 11 10 7 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_4 G r4_7) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                              · rcases e10 G with r1_2|b1_2
                                · rcases e39 G with r4_9|b4_9
                                  · exact Or.inl (fast9 111327431592225 0 1 4 9 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 92923608236065 0 1 8 10 11 6 7 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_9 (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 663695541025 0 1 2 3 5 4 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e47 G with r5_11|b5_11
                      · exact Or.inl (fast9 94559883462945 0 1 4 5 11 10 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e4 G with r0_6|b0_6
                        · rcases e33 G with r3_9|b3_9
                          · exact Or.inl (fast9 111327850803825 0 2 3 9 10 11 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 r9_10 (r10_11 G) (r11_1 G r1_11) r1_7 (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 150883618136320 2 3 9 6 7 4 5 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e10 G with r1_2|b1_2
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 128932233906465 0 1 8 9 10 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_7 G r7_10) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                              · rcases e27 G with r2_11|b2_11
                                · rcases e30 G with r3_6|b3_6
                                  · rcases e25 G with r2_9|b2_9
                                    · exact Or.inl (fast9 113800862775585 0 1 3 6 7 11 10 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_9 G r9_10) (r9_2 G r2_9) (r2_0 G r0_2))
                                    · exact Or.inr (fast10 427793335585 0 1 8 3 2 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                  · rcases e18 G with r1_10|b1_10
                                    · rcases e26 G with r2_10|b2_10
                                      · rcases e9 G with r0_11|b0_11
                                        · rcases e52 G with r7_8|b7_8
                                          · exact Or.inl (fast9 167633915757345 0 1 2 3 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                                          · rcases e8 G with r0_10|b0_10
                                            · rcases e43 G with r5_7|b5_7
                                              · exact Or.inl (fast9 167127114016545 0 1 4 5 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                                              · rcases e57 G with r8_11|b8_11
                                                · exact Or.inl (fast9 165443482436385 0 1 2 3 7 10 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_10 (r10_9 G r9_10) (r9_8 G) r8_11 (r11_0 G r0_11))
                                                · rcases e21 G with r2_5|b2_5
                                                  · exact Or.inl (fast9 167127650886945 0 1 4 5 2 3 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_7 r7_10 (r10_11 G) (r11_0 G r0_11))
                                                  · rcases e39 G with r4_9|b4_9
                                                    · exact Or.inl (fast9 111327431592225 0 1 4 9 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                                    · exact Or.inr (fast10 167569283948800 2 3 6 7 4 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) b4_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5))
                                            · exact Or.inr (fast10 169337785111585 0 1 8 2 3 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                        · exact Or.inr (fast10 185830459528225 0 1 8 2 3 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                      · exact Or.inr (fast10 111066150863905 0 1 8 2 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                                    · exact Or.inr (fast10 3343217166625 0 1 10 5 4 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 94573476447265 0 1 8 2 11 10 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 436383269665 0 1 2 3 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 436383265825 0 1 3 2 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
              · rcases e29 G with r3_5|b3_5
                · rcases e9 G with r0_11|b0_11
                  · rcases e27 G with r2_11|b2_11
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 130103954671905 0 1 7 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 167127499886625 0 1 4 5 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 111340316297505 0 1 8 9 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 131943010359585 0 1 4 5 3 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e1 G with r0_3|b0_3
                                · rcases e33 G with r3_9|b3_9
                                  · exact Or.inl (fast9 148846391023905 0 1 4 5 3 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                  · rcases e3 G with r0_5|b0_5
                                    · rcases e41 G with r4_11|b4_11
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 123147006784545 0 1 3 2 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e51 G with r6_11|b6_11
                                          · exact Or.inl (fast9 140739220822305 0 1 4 5 3 7 6 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 (r7_6 G) r6_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 169558736707840 2 3 9 5 4 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10))
                                      · exact Or.inr (fast10 113501360431360 2 3 9 5 4 11 10 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) b7_8 (b8_2 G b2_8))
                                    · exact Or.inr (fast10 7984489518625 0 1 8 9 3 2 10 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                · exact Or.inr (fast10 8810963183905 0 1 8 4 5 6 7 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 6159092626465 0 1 3 2 10 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_6 G b6_10) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 167632577974305 0 1 4 5 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 186244937294080 2 3 8 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 111340316297505 0 1 8 9 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 186244937285665 0 1 8 4 5 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e27 G with r2_11|b2_11
                  · rcases e9 G with r0_11|b0_11
                    · rcases e47 G with r5_11|b5_11
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 150634174493265 0 2 3 7 1 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_4 (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e11 G with r1_3|b1_3
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 111340316297505 0 1 8 9 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 11010558088225 0 1 8 2 3 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 11019148997665 0 1 3 2 8 4 5 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 9940824900385 0 1 2 3 5 4 6 7 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_0 G b0_8))
                      · rcases e14 G with r1_6|b1_6
                        · rcases e28 G with r3_4|b3_4
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 111327431592225 0 1 4 9 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 r9_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 76529459011840 2 3 5 11 10 7 6 4 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_2 G b2_8))
                          · exact Or.inr (fast10 95221442617600 2 3 4 5 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_7 G b7_10) (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8))
                        · exact Or.inr (fast10 111094755526945 0 1 6 7 10 11 5 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_10 (b10_11 G) (b11_5 G b5_11) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 185828325606145 0 8 2 3 5 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186253525131520 2 3 5 4 8 9 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
        · rcases e43 G with r5_7|b5_7
          · rcases e34 G with r3_10|b3_10
            · rcases e1 G with r0_3|b0_3
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 9303709028385 0 1 7 5 4 8 9 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_0 G r0_3))
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 8131182627105 0 1 7 5 8 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) r5_8 (r8_9 G) r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 8109708118305 0 1 7 5 4 9 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_9 r9_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 130103954671905 0 1 7 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e30 G with r3_6|b3_6
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 129743181941025 0 1 7 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 131942205199905 0 1 7 5 4 2 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 148847259048225 0 1 7 6 3 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_9 r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                · rcases e13 G with r1_5|b1_5
                                  · exact Or.inl (fast9 148435230550305 0 1 5 7 6 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_3 G r3_6) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 526539580705 0 1 5 4 2 3 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_0 G b0_8))
                            · rcases e11 G with r1_3|b1_3
                              · rcases e32 G with r3_8|b3_8
                                · exact Or.inl (fast9 76309489289505 0 1 7 11 10 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_9 G r9_10) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 186243832357120 2 3 8 7 6 9 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_11 G) (b11_2 G b2_11))
                              · exact Or.inr (fast10 94601109517345 0 1 3 2 11 10 4 5 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_4 G b4_10) (b4_5 G) b5_6 b6_8 (b8_0 G b0_8))
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 113250507524385 0 1 7 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e53 G with r7_9|b7_9
                              · rcases e25 G with r2_9|b2_9
                                · rcases e2 G with r0_4|b0_4
                                  · exact Or.inl (fast9 53190763037985 0 1 11 3 2 9 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_7 G r7_9) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                  · rcases e16 G with r1_8|b1_8
                                    · exact Or.inl (fast9 130032282408225 0 1 8 9 2 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
                                    · rcases e50 G with r6_10|b6_10
                                      · exact Or.inl (fast9 59855821903905 0 1 11 7 6 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_9 G r9_10) (r9_2 G r2_9) (r2_3 G) (r3_0 G r0_3))
                                      · rcases e13 G with r1_5|b1_5
                                        · exact Or.inl (fast9 130087046383905 0 1 5 7 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 r7_9 r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                        · exact Or.inr (fast10 94601070545185 0 1 5 4 11 10 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_0 G b0_8))
                                · exact Or.inr (fast10 389101614625 0 1 4 5 9 2 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_2 G b2_9) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                              · exact Or.inr (fast10 388279535905 0 1 4 5 9 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_0 G b0_8))
                            · exact Or.inr (fast10 75911802353185 0 1 4 11 10 2 3 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) b7_8 (b8_0 G b0_8))
              · rcases e52 G with r7_8|b7_8
                · exact Or.inl (fast9 130103954671905 0 1 7 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                · exact Or.inr (fast10 379941267745 0 1 4 5 9 6 7 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
            · rcases e9 G with r0_11|b0_11
              · rcases e41 G with r4_11|b4_11
                · rcases e8 G with r0_10|b0_10
                  · rcases e23 G with r2_7|b2_7
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 80844981338145 0 1 7 11 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) r9_10 (r10_0 G r0_10))
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 167633383391265 0 1 7 5 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                        · rcases e51 G with r6_11|b6_11
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 167633378890785 0 1 7 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                            · rcases e10 G with r1_2|b1_2
                              · exact Or.inl (fast9 150634441949985 0 1 2 3 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e54 G with r7_10|b7_10
                                · rcases e57 G with r8_11|b8_11
                                  · exact Or.inl (fast9 116029346829345 0 1 7 2 3 11 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 92865927197200 1 2 3 10 11 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) (b4_1 G b1_4))
                                · exact Or.inr (fast10 5542245843745 0 1 2 3 10 7 6 4 5 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_0 G b0_8))
                          · exact Or.inr (fast10 113292735645985 0 1 4 5 6 11 10 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_0 G b0_8))
                    · exact Or.inr (fast10 9940253247265 0 1 4 5 6 7 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact Or.inr (fast10 11437586225185 0 1 4 5 6 9 8 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_10 (b10_0 G b0_10))
                · rcases e23 G with r2_7|b2_7
                  · rcases e10 G with r1_2|b1_2
                    · rcases e52 G with r7_8|b7_8
                      · exact Or.inl (fast9 167633915757345 0 1 2 3 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 74193821835520 2 3 10 11 4 5 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) b7_8 (b8_2 G b2_8))
                    · exact Or.inr (fast10 111093783937825 0 1 2 3 10 11 4 5 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 b6_8 (b8_0 G b0_8))
                  · exact Or.inr (fast10 9940253247265 0 1 4 5 6 7 2 3 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_0 G b0_8))
              · exact Or.inr (fast10 185843323209505 0 1 4 5 6 8 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 (b8_2 G b2_8) (b2_3 G) b3_10 (b10_11 G) (b11_0 G b0_11))
          · rcases e28 G with r3_4|b3_4
            · rcases e30 G with r3_6|b3_6
              · rcases e9 G with r0_11|b0_11
                · rcases e59 G with r9_11|b9_11
                  · rcases e44 G with r5_8|b5_8
                    · exact Or.inl (fast9 158910306926625 0 1 7 3 4 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 167633379213345 0 1 7 3 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_4 r4_8 (r8_9 G) r9_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 111340316297505 0 1 8 9 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · rcases e8 G with r0_10|b0_10
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 130103954671905 0 1 7 8 9 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e27 G with r2_11|b2_11
                              · exact Or.inl (fast9 133591535212065 0 1 7 6 3 2 11 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_11 (r11_9 G r9_11) r9_10 (r10_0 G r0_10))
                              · rcases e50 G with r6_10|b6_10
                                · exact Or.inl (fast9 129056049760545 0 1 7 6 10 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_9 G r9_10) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · exact Or.inr (fast10 148478466656545 0 1 4 5 7 6 10 11 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_2 G b2_11) b2_8 (b8_0 G b0_8))
                          · rcases e26 G with r2_10|b2_10
                            · exact Or.inl (fast9 166576884045345 0 1 7 6 3 2 10 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_9 G r9_10) r9_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 11511959587105 0 1 4 5 7 6 9 8 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_2 G b2_8) b2_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 151158526246945 0 1 4 5 7 6 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                · exact Or.inr (fast10 186334308401185 0 1 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e9 G with r0_11|b0_11
                · rcases e53 G with r7_9|b7_9
                  · rcases e26 G with r2_10|b2_10
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 297164835105 0 1 7 9 8 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                      · rcases e41 G with r4_11|b4_11
                        · exact Or.inl (fast9 111326358112545 0 1 7 9 10 11 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 r9_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 5773251343905 0 1 7 9 10 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 r9_10 (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                          · exact Or.inr (fast10 76375669276705 0 1 4 11 10 8 9 6 7 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_0 G b0_5))
                    · exact Or.inr (fast10 9940001585185 0 1 4 5 7 6 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact Or.inr (fast10 388279535905 0 1 4 5 9 7 6 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 185851913135905 0 1 4 5 6 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e9 G with r0_11|b0_11
              · rcases e27 G with r2_11|b2_11
                · rcases e17 G with r1_9|b1_9
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 92567114909985 0 1 9 10 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 r9_10 (r10_11 G) (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e53 G with r7_9|b7_9
                        · rcases e8 G with r0_10|b0_10
                          · rcases e32 G with r3_8|b3_8
                            · exact Or.inl (fast9 148868666771745 0 1 7 3 8 9 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_8 (r8_9 G) r9_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 167333083506465 0 1 9 7 6 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e21 G with r2_5|b2_5
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 10192770435105 0 1 7 9 8 4 5 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) r2_10 (r10_0 G r0_10))
                                  · rcases e40 G with r4_10|b4_10
                                    · exact Or.inl (fast9 167126579496225 0 1 7 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                                    · exact Or.inr (fast10 93022389993505 0 1 4 10 11 6 7 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) (b8_0 G b0_8))
                                · exact Or.inr (fast10 663444735265 0 1 4 3 2 5 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_5 b5_7 (b7_6 G) b6_9 (b9_8 G) (b8_0 G b0_8))
                          · exact Or.inr (fast10 169831731250465 0 1 4 3 2 8 9 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_6 G b6_9) b6_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 151021372506145 0 1 4 5 9 7 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_7 G b7_9) (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                      · exact Or.inr (fast10 130403931473185 0 1 4 3 2 10 11 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_6 G b6_11) b6_9 (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 250524174625 0 1 9 6 7 5 4 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_0 G b0_8))
                · exact Or.inr (fast10 186334308409600 2 3 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
              · exact Or.inr (fast10 186334308401185 0 1 4 5 7 6 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_340 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (b5_6 : G.blue 5 6) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (r5_10 : G.red 5 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e2 G with r0_4|b0_4
  · exact Or.inl (fast9 113250780394065 0 2 3 7 1 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_0 G r0_4))
  · rcases e20 G with r2_4|b2_4
    · exact Or.inl (fast9 94558813178145 0 1 7 3 11 10 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
    · rcases e52 G with r7_8|b7_8
      · rcases e39 G with r4_9|b4_9
        · rcases e11 G with r1_3|b1_3
          · exact Or.inl (fast9 167487357722640 1 3 7 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_1 G r1_11))
          · rcases e9 G with r0_11|b0_11
            · exact Or.inl (fast9 167487357714465 0 1 7 8 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
            · exact Or.inr (fast10 186332867802145 0 1 3 2 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
        · rcases e38 G with r4_8|b4_8
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 76519949402145 0 1 7 11 10 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e11 G with r1_3|b1_3
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 57754430867745 0 1 11 10 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e5 G with r0_7|b0_7
                  · exact Or.inl (fast9 75903084736545 0 1 3 11 10 5 4 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_7 G r7_8) (r7_0 G r0_7))
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 148452061546785 0 1 7 8 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · exact Or.inr (fast10 132667836532225 0 7 6 5 4 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · rcases e51 G with r6_11|b6_11
                · rcases e54 G with r7_10|b7_10
                  · rcases e27 G with r2_11|b2_11
                    · exact Or.inl (fast9 148452061546785 0 1 7 8 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · exact Or.inr (fast10 95137830679585 0 1 3 2 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                  · exact Or.inr (fast10 10585070973985 0 1 3 2 4 5 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_0 G b0_9))
                · exact Or.inr (fast10 151320411845665 0 1 3 2 4 5 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 129760362531105 0 1 7 8 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_5 G r5_8) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e51 G with r6_11|b6_11
              · rcases e11 G with r1_3|b1_3
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 129743182924065 0 1 7 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e17 G with r1_9|b1_9
                    · exact Or.inl (fast9 123370083485985 0 1 9 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e34 G with r3_10|b3_10
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 95658390358305 0 1 7 6 11 5 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) r5_10 (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 111276570837025 0 1 9 8 10 11 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) b5_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e4 G with r0_6|b0_6
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 70740124645665 0 1 3 11 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                            · exact Or.inr (fast10 74039204389120 2 3 10 11 9 8 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4))
                          · exact Or.inr (fast10 5721074198305 0 1 9 8 10 3 2 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 5721040774945 0 1 9 8 10 3 2 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                · rcases e4 G with r0_6|b0_6
                  · rcases e22 G with r2_6|b2_6
                    · rcases e54 G with r7_10|b7_10
                      · rcases e12 G with r1_4|b1_4
                        · exact Or.inl (fast9 5499324168225 0 1 4 5 10 7 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_7 G r7_10) (r7_3 G r3_7) (r3_2 G) r2_6 (r6_0 G r0_6))
                        · rcases e28 G with r3_4|b3_4
                          · exact Or.inl (fast9 148435032686625 0 1 7 3 4 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_6 G r6_11) (r6_0 G r0_6))
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 129743182924065 0 1 7 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e7 G with r0_9|b0_9
                              · exact Or.inl (fast9 53431372891425 0 1 11 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 727586255905 0 1 3 2 4 7 6 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 b4_7 (b7_6 G) (b6_5 G b5_6) b5_8 (b8_9 G) (b9_0 G b0_9))
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 53431372891425 0 1 11 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
                        · exact Or.inr (fast10 10585070973985 0 1 3 2 4 5 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_0 G b0_9))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e50 G with r6_10|b6_10
                        · rcases e8 G with r0_10|b0_10
                          · rcases e27 G with r2_11|b2_11
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 148434881693985 0 1 7 3 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                              · rcases e33 G with r3_9|b3_9
                                · exact Or.inl (fast9 141099221935905 0 1 7 8 9 3 2 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 140962319853345 0 1 9 8 7 3 2 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_6 G r6_11) (r6_0 G r0_6))
                                  · rcases e41 G with r4_11|b4_11
                                    · exact Or.inl (fast9 115449535087905 0 1 7 3 2 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                                    · exact Or.inr (fast10 132667317560080 1 3 2 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 95137830679585 0 1 3 2 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 11648042939425 0 1 3 2 6 4 5 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 7176984343585 0 1 3 2 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                      · exact Or.inr (fast10 186397292311585 0 1 3 2 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e50 G with r6_10|b6_10
                      · rcases e26 G with r2_10|b2_10
                        · rcases e9 G with r0_11|b0_11
                          · rcases e12 G with r1_4|b1_4
                            · exact Or.inl (fast9 163829384443425 0 1 4 5 10 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_7 r7_11 (r11_0 G r0_11))
                            · rcases e33 G with r3_9|b3_9
                              · exact Or.inl (fast9 167487350007585 0 1 7 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                              · rcases e41 G with r4_11|b4_11
                                · exact Or.inl (fast9 164927557354785 0 1 7 3 2 10 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_5 G r5_10) (r5_4 G) r4_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 130038902566945 0 1 3 9 8 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_0 G b0_6))
                          · exact Or.inr (fast10 186397292311585 0 1 3 2 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                        · exact Or.inr (fast10 6004542026785 0 1 3 2 10 8 9 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 10475599639585 0 1 3 2 4 5 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_0 G b0_6))
                    · exact Or.inr (fast10 94588242506785 0 1 3 2 11 10 8 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_0 G b0_6))
              · rcases e17 G with r1_9|b1_9
                · rcases e32 G with r3_8|b3_8
                  · rcases e37 G with r4_7|b4_7
                    · exact Or.inl (fast9 129743182924065 0 1 7 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 92390655297825 0 1 5 10 11 7 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 130105703268385 0 1 5 8 9 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                  · rcases e8 G with r0_10|b0_10
                    · exact Or.inl (fast9 151067958456945 0 2 3 7 8 9 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_8 (r8_9 G) (r9_1 G r1_9) r1_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e43 G with r5_7|b5_7
                        · exact Or.inl (fast9 76521022698000 1 2 3 11 10 5 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) r5_7 r7_8 (r8_9 G) (r9_1 G r1_9))
                        · exact Or.inr (fast10 111340712239360 2 3 8 9 10 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_2 G b2_4))
                      · exact Or.inr (fast10 169346407482145 0 1 2 3 8 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_4 G b4_8) (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_0 G b0_10))
                · rcases e37 G with r4_7|b4_7
                  · exact Or.inl (fast9 129743182924065 0 1 7 4 5 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e1 G with r0_3|b0_3
                    · rcases e33 G with r3_9|b3_9
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 92940411113505 0 1 5 10 11 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                        · exact Or.inr (fast10 130105703268385 0 1 5 8 9 10 11 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                      · rcases e10 G with r1_2|b1_2
                        · rcases e11 G with r1_3|b1_3
                          · rcases e3 G with r0_5|b0_5
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 131943099281985 0 2 3 1 6 7 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                              · exact Or.inr (fast10 76373159479585 0 1 6 11 10 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_0 G b0_4))
                            · exact Or.inr (fast10 111276288704545 0 1 9 8 10 11 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 130038869143585 0 1 3 9 8 10 11 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 371925336865 0 1 2 3 9 8 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                    · exact Or.inr (fast10 225323821345 0 1 9 8 5 6 7 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_6 (b6_7 G) (b7_4 G b4_7) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
      · rcases e14 G with r1_6|b1_6
        · rcases e27 G with r2_11|b2_11
          · rcases e28 G with r3_4|b3_4
            · exact Or.inl (fast9 148434881693985 0 1 7 3 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_4 (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
            · rcases e12 G with r1_4|b1_4
              · exact Or.inl (fast9 111052557879585 0 1 4 5 10 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e8 G with r0_10|b0_10
                · rcases e29 G with r3_5|b3_5
                  · exact Or.inl (fast9 148435200137505 0 1 6 7 3 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_5 r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 115449853857825 0 1 6 7 3 11 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_0 G r0_10))
                    · exact Or.inr (fast10 167633986658560 2 3 5 6 7 8 9 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4))
                · rcases e33 G with r3_9|b3_9
                  · rcases e22 G with r2_6|b2_6
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 141180994083105 0 1 6 7 3 9 8 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_9 (r9_8 G) r8_11 (r11_2 G r2_11) (r2_0 G r0_2))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 148435150125345 0 1 3 7 4 5 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                          · exact Or.inr (fast10 169841350869025 0 1 4 7 6 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                        · exact Or.inr (fast10 11036042540065 0 1 3 2 4 5 6 7 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_8 b8_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 11649931232545 0 1 4 3 2 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 131942528865825 0 1 6 7 3 2 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_5 G r5_10) (r5_0 G r0_5))
                    · exact Or.inr (fast10 444690813985 0 1 4 2 3 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
          · rcases e29 G with r3_5|b3_5
            · exact Or.inl (fast9 94559131437345 0 1 6 7 11 10 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_5 G r5_10) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 186398983594240 2 3 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
        · rcases e33 G with r3_9|b3_9
          · rcases e26 G with r2_10|b2_10
            · rcases e9 G with r0_11|b0_11
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 167422127911425 0 2 3 9 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e47 G with r5_11|b5_11
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 167470177861665 0 1 7 3 9 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_4 G r4_9) (r4_5 G) r5_10 (r10_11 G) (r11_0 G r0_11))
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 167495947272225 0 1 7 3 9 8 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_5 G r5_8) r5_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e51 G with r6_11|b6_11
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 95658390362145 0 1 7 6 11 5 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) r5_10 (r10_2 G r2_10) (r2_3 G) (r3_0 G r0_3))
                          · exact Or.inr (fast10 434923677985 0 1 6 7 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                        · rcases e1 G with r0_3|b0_3
                          · rcases e37 G with r4_7|b4_7
                            · exact Or.inl (fast9 164927555012385 0 1 7 4 5 10 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_3 G) r3_11 (r11_0 G r0_11))
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 166027136620065 0 1 7 6 3 2 10 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_10 (r10_5 G r5_10) r5_11 (r11_0 G r0_11))
                              · rcases e16 G with r1_8|b1_8
                                · exact Or.inl (fast9 166314027013665 0 1 8 9 3 2 10 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_5 G r5_10) r5_11 (r11_0 G r0_11))
                                · exact Or.inr (fast10 113813506097185 0 1 8 7 6 11 10 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_11 (b11_10 G) (b10_9 G b9_10) (b9_5 G b5_9) (b5_4 G) (b4_0 G b0_4))
                          · exact Or.inr (fast10 434923677985 0 1 6 7 8 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 148868995612705 0 1 6 7 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_0 G b0_4))
              · rcases e30 G with r3_6|b3_6
                · rcases e32 G with r3_8|b3_8
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 57204675086625 0 1 11 10 5 4 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 186389827551265 0 1 6 7 8 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_4 G b4_8) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186397336298785 0 1 6 4 2 3 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186367278990625 0 1 6 3 2 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e28 G with r3_4|b3_4
              · exact Or.inl (fast9 75867114408225 0 1 7 11 10 5 4 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_3 G r3_4) (r3_2 G) (r2_0 G r0_2))
              · exact Or.inr (fast10 8131497859105 0 1 6 7 8 9 10 2 3 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) b3_4 (b4_0 G b0_4))
          · rcases e9 G with r0_11|b0_11
            · rcases e21 G with r2_5|b2_5
              · rcases e51 G with r6_11|b6_11
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 97857415702305 0 1 7 6 11 3 2 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_5 r5_10 (r10_0 G r0_10))
                  · exact Or.inr (fast10 11583581681185 0 1 6 5 4 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 76373159479585 0 1 6 11 10 8 9 3 2 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_4 (b4_0 G b0_4))
              · exact Or.inr (fast10 434925893665 0 1 6 7 8 9 3 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_4 G) (b4_0 G b0_4))
            · exact Or.inr (fast10 186332911789345 0 1 6 4 2 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_2 G b2_4) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_341 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (_b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (b5_6 : G.blue 5 6) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (b5_10 : G.blue 5 10) (r6_8 : G.red 6 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e7 G with r0_9|b0_9
  · exact Or.inl (fast9 71023307272785 0 2 3 11 1 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_1 G r1_11) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_0 G r0_9))
  · rcases e25 G with r2_9|b2_9
    · exact Or.inl (fast9 53357821577505 0 1 11 3 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
    · rcases e59 G with r9_11|b9_11
      · exact Or.inl (fast9 123579966458145 0 1 7 6 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
      · rcases e12 G with r1_4|b1_4
        · rcases e23 G with r2_7|b2_7
          · rcases e44 G with r5_8|b5_8
            · exact Or.inl (fast9 23458973985 0 1 4 5 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 298332686625 0 1 4 9 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
              · rcases e54 G with r7_10|b7_10
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 53148190263585 0 1 11 3 9 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                  · rcases e16 G with r1_8|b1_8
                    · exact Or.inl (fast9 129756666300705 0 1 8 6 7 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_6 G r6_8) (r6_7 G) r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e5 G with r0_7|b0_7
                      · rcases e4 G with r0_6|b0_6
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 113251849558305 0 1 4 5 3 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e41 G with r4_11|b4_11
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 123147605206305 0 1 4 5 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                              · rcases e52 G with r7_8|b7_8
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 123164176910625 0 1 4 8 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_6 G r6_8) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e8 G with r0_10|b0_10
                                    · rcases e17 G with r1_9|b1_9
                                      · exact Or.inl (fast9 150858125832225 0 1 9 8 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e43 G with r5_7|b5_7
                                        · exact Or.inl (fast9 150634439603745 0 1 4 5 7 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e50 G with r6_10|b6_10
                                          · exact Or.inl (fast9 80266362312225 0 1 4 11 3 2 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) r6_10 (r10_0 G r0_10))
                                          · exact Or.inr (fast10 167827580649505 0 1 8 4 5 7 6 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) b5_7 (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 169887436928545 0 1 8 4 5 2 3 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 701245069345 0 1 8 7 6 4 5 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 93059064170785 0 1 8 10 11 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_0 G b0_9))
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 113251849558305 0 1 4 5 3 11 10 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_2 G r2_7) (r2_0 G r0_2))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e34 G with r3_10|b3_10
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 148435416344865 0 1 4 5 7 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                · exact Or.inr (fast10 92786771034145 0 1 8 10 11 9 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 7984520979745 0 1 8 9 2 3 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 113537637221665 0 1 8 9 2 11 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_2 G b2_9) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 94848606011425 0 1 8 9 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · rcases e29 G with r3_5|b3_5
                  · rcases e16 G with r1_8|b1_8
                    · rcases e27 G with r2_11|b2_11
                      · exact Or.inl (fast9 105593787532560 1 4 5 3 2 11 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_1 G r1_8))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 28039141665 0 1 4 5 3 8 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                        · exact Or.inr (fast10 167827831333120 2 3 8 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                    · exact Or.inr (fast10 167827831324705 0 1 8 5 4 6 7 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e57 G with r8_11|b8_11
                      · rcases e18 G with r1_10|b1_10
                        · exact Or.inl (fast9 73690733644065 0 1 10 11 8 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_6 G r6_8) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 3986895046945 0 1 10 7 6 4 5 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_0 G b0_9))
                      · exact Or.inr (fast10 149161617137920 2 3 5 4 6 7 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_8 G b8_11) (b8_9 G) (b9_2 G b2_9))
                    · exact Or.inr (fast10 10585069994785 0 1 2 3 5 4 6 7 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_0 G b0_9))
          · rcases e32 G with r3_8|b3_8
            · rcases e18 G with r1_10|b1_10
              · exact Or.inl (fast9 73698786707745 0 1 10 11 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
              · rcases e3 G with r0_5|b0_5
                · exact Or.inl (fast9 18884342385 0 2 3 8 6 7 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) (r5_0 G r0_5))
                · exact Or.inr (fast10 3661336479265 0 1 10 8 9 2 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9) b2_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
            · exact Or.inr (fast10 94848606019840 2 3 8 9 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
        · rcases e32 G with r3_8|b3_8
          · rcases e54 G with r7_10|b7_10
            · exact Or.inl (fast9 57206112291105 0 1 11 10 7 6 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_8 (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
            · rcases e1 G with r0_3|b0_3
              · rcases e29 G with r3_5|b3_5
                · rcases e6 G with r0_8|b0_8
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 434672996385 0 1 7 6 8 9 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_0 G r0_3))
                    · rcases e34 G with r3_10|b3_10
                      · exact Or.inl (fast9 92399644717665 0 2 3 10 11 1 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11) r1_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                      · exact Or.inr (fast10 8385475086625 0 1 4 5 6 7 10 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_3 G b3_10) (b3_2 G) b2_9 (b9_0 G b0_9))
                  · exact Or.inr (fast10 149097193603105 0 1 4 5 6 7 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                · rcases e8 G with r0_10|b0_10
                  · exact Or.inl (fast9 150651967386225 0 2 3 8 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_6 G r6_8) (r6_7 G) (r7_1 G r1_7) r1_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e24 G with r2_8|b2_8
                    · rcases e26 G with r2_10|b2_10
                      · exact Or.inl (fast9 148456417039905 0 1 7 6 8 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 53293397068065 0 1 11 3 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                        · exact Or.inr (fast10 11478707164705 0 1 4 5 3 2 9 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_6 G b6_9) (b6_7 G) b7_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 169904615675425 0 1 4 5 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 8248036141345 0 1 4 5 6 7 10 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_10 (b10_9 G b9_10) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
          · rcases e23 G with r2_7|b2_7
            · rcases e6 G with r0_8|b0_8
              · rcases e54 G with r7_10|b7_10
                · rcases e22 G with r2_6|b2_6
                  · exact Or.inl (fast9 92398570989345 0 1 7 10 11 3 2 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_6 r6_8 (r8_0 G r0_8))
                  · rcases e18 G with r1_10|b1_10
                    · exact Or.inl (fast9 73707947054625 0 1 10 11 3 2 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) r2_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                    · exact Or.inr (fast10 4024489576225 0 1 10 5 4 6 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_2 G b2_6) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
                · rcases e26 G with r2_10|b2_10
                  · exact Or.inl (fast9 57215272641825 0 1 11 10 2 3 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_7 (r7_6 G) r6_8 (r8_0 G r0_8))
                  · exact Or.inr (fast10 7324328757025 0 1 4 6 7 10 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 111574664845345 0 1 4 5 10 11 9 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9) (b2_3 G) b3_8 (b8_0 G b0_8))
            · exact Or.inr (fast10 727548397345 0 1 4 5 6 7 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_8 (b8_9 G) (b9_0 G b0_9))

theorem b910_342 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (b5_6 : G.blue 5 6) (r3_7 : G.red 3 7) (_b9_10 : G.blue 9 10) (b5_10 : G.blue 5 10) (b6_8 : G.blue 6 8) (r1_4 : G.red 1 4) (r5_8 : G.red 5 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · exact Or.inl (fast9 158692434673680 1 4 5 8 9 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_1 G r1_11))
  · rcases e25 G with r2_9|b2_9
    · exact Or.inl (fast9 158692602443280 1 4 5 8 9 2 3 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_7 r7_11 (r11_1 G r1_11))
    · rcases e5 G with r0_7|b0_7
      · rcases e33 G with r3_9|b3_9
        · exact Or.inl (fast9 141173700390945 0 1 4 5 8 9 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 123579098433825 0 1 4 5 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 123168392186145 0 1 4 5 8 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_7 G r7_8) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
            · rcases e20 G with r2_4|b2_4
              · rcases e8 G with r0_10|b0_10
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 435675171105 0 1 4 5 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                  · rcases e28 G with r3_4|b3_4
                    · rcases e7 G with r0_9|b0_9
                      · exact Or.inl (fast9 653648086305 0 1 7 3 2 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 150634975487265 0 1 5 4 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 167844724867105 0 1 5 4 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                    · exact Or.inr (fast10 167844725858560 2 3 4 5 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                · rcases e29 G with r3_5|b3_5
                  · rcases e27 G with r2_11|b2_11
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 582243013665 0 1 4 2 3 5 8 9 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_5 r5_8 (r8_9 G) (r9_7 G r7_9) (r7_0 G r0_7))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 140752793728545 0 1 8 5 4 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_0 G r0_7))
                        · exact Or.inr (fast10 169888596754465 0 1 8 7 6 4 5 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 186059967504640 2 3 9 5 4 6 7 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_2 G b2_11))
                  · exact Or.inr (fast10 167844724875520 2 3 5 4 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
              · exact Or.inr (fast10 76100253917440 2 3 9 11 10 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_2 G b2_4))
      · rcases e11 G with r1_3|b1_3
        · rcases e41 G with r4_11|b4_11
          · rcases e7 G with r0_9|b0_9
            · exact Or.inl (fast9 88614846738465 0 1 3 7 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
            · rcases e34 G with r3_10|b3_10
              · rcases e53 G with r7_9|b7_9
                · exact Or.inl (fast9 435675171105 0 1 4 5 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e33 G with r3_9|b3_9
                  · exact Or.inl (fast9 53283369814305 0 1 11 4 5 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                  · rcases e20 G with r2_4|b2_4
                    · rcases e59 G with r9_11|b9_11
                      · exact Or.inl (fast9 70738119244065 0 1 3 11 9 8 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_9 G r9_11) (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                      · rcases e16 G with r1_8|b1_8
                        · exact Or.inl (fast9 105567884773665 0 1 8 5 4 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                        · exact Or.inr (fast10 94848606011425 0 1 8 9 11 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e57 G with r8_11|b8_11
                      · exact Or.inl (fast9 105576474577185 0 1 4 5 8 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 r8_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · exact Or.inr (fast10 132174491296000 2 3 9 7 6 8 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_7 G b7_9) (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_2 G b2_4))
              · rcases e10 G with r1_2|b1_2
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 123368646281505 0 1 9 8 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · exact Or.inr (fast10 6806071432225 0 1 9 2 3 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 6223548597025 0 1 2 3 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
          · rcases e10 G with r1_2|b1_2
            · rcases e17 G with r1_9|b1_9
              · rcases e18 G with r1_10|b1_10
                · rcases e1 G with r0_3|b0_3
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 148657413722145 0 1 9 8 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                    · rcases e53 G with r7_9|b7_9
                      · exact Or.inl (fast9 435675171105 0 1 4 5 8 9 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                      · rcases e29 G with r3_5|b3_5
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 123579098433825 0 1 4 5 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e32 G with r3_8|b3_8
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 225223018785 0 1 9 8 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                              · rcases e22 G with r2_6|b2_6
                                · exact Or.inl (fast9 105555133946145 0 1 4 5 3 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e28 G with r3_4|b3_4
                                  · exact Or.inl (fast9 150785300455440 1 9 8 5 4 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) (r4_3 G r3_4) r3_7 r7_11 (r11_10 G) (r10_1 G r1_10))
                                  · rcases e8 G with r0_10|b0_10
                                    · exact Or.inl (fast9 150656451305505 0 1 4 5 8 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_3 G r3_8) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                    · exact Or.inr (fast10 11584121754625 0 7 6 2 3 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_2 G b2_6) (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 93061614280960 2 3 8 10 11 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_2 G b2_9))
                        · exact Or.inr (fast10 95277813080320 2 3 5 4 11 10 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_2 G b2_9))
                  · exact Or.inr (fast10 6896265732865 0 3 2 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 74185517105185 0 1 10 11 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 113493055701025 0 1 9 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
            · exact Or.inr (fast10 6896265724705 0 1 2 9 8 10 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
        · exact Or.inr (fast10 8068792333345 0 1 3 2 9 8 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_5 G b5_10) b5_6 (b6_7 G) (b7_0 G b0_7))

theorem b910_343 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (_b5_6 : G.blue 5 6) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (b5_10 : G.blue 5 10) (b6_8 : G.blue 6 8) (r1_4 : G.red 1 4) (b5_8 : G.blue 5 8) (r0_6 : G.red 0 6) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e40 G with r4_10|b4_10
  · exact Or.inl (fast9 75868601201265 0 2 3 11 10 4 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_1 G r1_4) r1_7 (r7_6 G) (r6_0 G r0_6))
  · rcases e27 G with r2_11|b2_11
    · rcases e29 G with r3_5|b3_5
      · exact Or.inl (fast9 123147605202465 0 1 4 5 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
      · rcases e21 G with r2_5|b2_5
        · exact Or.inl (fast9 123147605206305 0 1 4 5 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
        · rcases e47 G with r5_11|b5_11
          · exact Or.inl (fast9 87963233121825 0 1 4 5 11 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_2 G r2_11) (r2_3 G) r3_7 (r7_6 G) (r6_0 G r0_6))
          · rcases e17 G with r1_9|b1_9
            · rcases e32 G with r3_8|b3_8
              · exact Or.inl (fast9 123370939110945 0 1 9 8 3 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · rcases e18 G with r1_10|b1_10
                · rcases e53 G with r7_9|b7_9
                  · exact Or.inl (fast9 76349637145185 0 2 3 11 10 1 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_9 (r9_7 G r7_9) (r7_6 G) (r6_0 G r0_6))
                  · exact Or.inr (fast10 167414984024320 2 3 8 9 7 6 4 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_5 G b5_11) (b5_2 G b2_5))
                · rcases e5 G with r0_7|b0_7
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 70813424300625 0 2 3 11 1 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_1 G r1_11) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e25 G with r2_9|b2_9
                        · rcases e6 G with r0_8|b0_8
                          · exact Or.inl (fast9 88550179628865 0 6 7 1 11 3 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_0 G r0_8))
                          · rcases e54 G with r7_10|b7_10
                            · exact Or.inl (fast9 113458154591265 0 1 9 2 3 11 10 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 3342649956385 0 1 10 7 6 4 5 2 3 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_7 G b7_10) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_0 G b0_8))
                        · exact Or.inr (fast10 76594420261120 2 3 5 11 10 4 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9))
                      · exact Or.inr (fast10 3317166483745 0 1 10 8 7 6 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 3335735506465 0 1 10 4 5 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
            · rcases e5 G with r0_7|b0_7
              · rcases e8 G with r0_10|b0_10
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 150634439599905 0 1 4 5 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e20 G with r2_4|b2_4
                    · exact Or.inl (fast9 150633932224065 0 6 7 1 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_4 (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e33 G with r3_9|b3_9
                      · rcases e52 G with r7_8|b7_8
                        · exact Or.inl (fast9 150994675590945 0 1 7 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 76310986236160 2 3 5 11 10 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_2 G b2_4))
                      · exact Or.inr (fast10 150858133807360 2 3 9 8 6 7 5 11 10 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_4 G b4_10) (b4_2 G b2_4))
                · rcases e23 G with r2_7|b2_7
                  · rcases e52 G with r7_8|b7_8
                    · rcases e30 G with r3_6|b3_6
                      · rcases e54 G with r7_10|b7_10
                        · rcases e37 G with r4_7|b4_7
                          · exact Or.inl (fast9 111051899373345 0 1 4 7 10 11 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 r7_10 (r10_11 G) (r11_2 G r2_11) (r2_3 G) r3_6 (r6_0 G r0_6))
                          · exact Or.inr (fast10 169549832323105 0 1 9 8 6 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 53221238261025 0 1 11 3 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 11203831616545 0 1 9 2 3 5 4 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_2 G b2_9) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 11218547468065 0 1 9 8 6 3 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_3 G b3_6) (b3_2 G) b2_5 (b5_4 G) b4_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 169549580664865 0 1 9 8 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 11220158547745 0 1 9 8 6 7 2 3 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_5 b5_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 113475877077025 0 1 9 8 5 11 10 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_11 (b11_10 G) (b10_4 G b4_10) b4_6 (b6_7 G) (b7_0 G b0_7))
    · rcases e33 G with r3_9|b3_9
      · rcases e16 G with r1_8|b1_8
        · exact Or.inl (fast9 123443953545825 0 2 3 9 8 1 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_1 G r1_8) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
        · rcases e1 G with r0_3|b0_3
          · rcases e53 G with r7_9|b7_9
            · rcases e38 G with r4_8|b4_8
              · exact Or.inl (fast9 123508378263585 0 1 4 8 9 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · rcases e29 G with r3_5|b3_5
                · exact Or.inl (fast9 123147605324385 0 2 3 5 4 1 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                · rcases e54 G with r7_10|b7_10
                  · rcases e52 G with r7_8|b7_8
                    · exact Or.inl (fast9 57682752997665 0 1 11 10 7 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 186398983594240 2 3 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                  · exact Or.inr (fast10 186116086309120 2 3 5 9 8 4 6 7 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) b7_10 (b10_11 G) (b11_2 G b2_11))
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 123147605324385 0 2 3 5 4 1 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
              · exact Or.inr (fast10 186334559084800 2 3 5 4 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
          · exact Or.inr (fast10 148447028422945 0 1 8 6 4 5 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
      · rcases e43 G with r5_7|b5_7
        · exact Or.inl (fast9 70371050402385 0 2 3 11 1 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_1 G r1_11) r1_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
        · exact Or.inr (fast10 186042537222400 2 3 9 8 5 7 6 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_5 G b5_8) b5_7 (b7_6 G) (b6_4 G b4_6) b4_10 (b10_11 G) (b11_2 G b2_11))

theorem b910_344 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (_b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (_r1_11 : G.red 1 11) (b5_6 : G.blue 5 6) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (b5_10 : G.blue 5 10) (b6_8 : G.blue 6 8) (r1_4 : G.red 1 4) (b5_8 : G.blue 5 8) (b0_6 : G.blue 0 6) (r2_10 : G.red 2 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e29 G with r3_5|b3_5
  · exact Or.inl (fast9 131943010359585 0 1 4 5 3 7 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
  · rcases e41 G with r4_11|b4_11
    · rcases e43 G with r5_7|b5_7
      · exact Or.inl (fast9 131942741928225 0 1 4 5 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
      · rcases e17 G with r1_9|b1_9
        · rcases e49 G with r6_9|b6_9
          · exact Or.inl (fast9 132148963076385 0 1 9 6 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_6 G r6_9) (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
          · rcases e52 G with r7_8|b7_8
            · exact Or.inl (fast9 132166075836705 0 1 9 8 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
            · rcases e28 G with r3_4|b3_4
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 132164733987105 0 1 9 8 4 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_3 G r3_4) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                · rcases e27 G with r2_11|b2_11
                  · rcases e50 G with r6_10|b6_10
                    · exact Or.inl (fast9 148435512805665 0 1 4 3 7 6 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 92360597336865 0 1 2 10 11 7 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) r3_4 (r4_5 G) (r5_0 G r0_5))
                        · rcases e24 G with r2_8|b2_8
                          · rcases e51 G with r6_11|b6_11
                            · exact Or.inl (fast9 131942838389025 0 1 4 3 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                            · rcases e1 G with r0_3|b0_3
                              · exact Or.inl (fast9 129965710939425 0 1 9 8 2 10 11 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_3 G r3_4) (r3_0 G r0_3))
                              · rcases e14 G with r1_6|b1_6
                                · exact Or.inl (fast9 131942519822625 0 1 6 7 3 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                · exact Or.inr (fast10 76308744282145 0 1 6 11 10 9 8 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                          · rcases e11 G with r1_3|b1_3
                            · rcases e14 G with r1_6|b1_6
                              · exact Or.inl (fast9 131942519822625 0 1 6 7 3 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) r3_4 r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 131942838389025 0 1 4 3 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                  · exact Or.inr (fast10 76308744804385 0 1 6 11 10 9 8 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_0 G b0_5))
                                · exact Or.inr (fast10 185851880695585 0 1 6 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 8130549855265 0 1 3 2 8 9 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
                      · exact Or.inr (fast10 10475598660385 0 1 2 3 5 4 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_0 G b0_6))
                  · exact Or.inr (fast10 186398983594240 2 3 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
              · rcases e27 G with r2_11|b2_11
                · rcases e10 G with r1_2|b1_2
                  · rcases e24 G with r2_8|b2_8
                    · rcases e3 G with r0_5|b0_5
                      · exact Or.inl (fast9 129743187363105 0 1 7 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                      · rcases e22 G with r2_6|b2_6
                        · rcases e9 G with r0_11|b0_11
                          · exact Or.inl (fast9 158554992444705 0 1 9 8 2 6 7 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_0 G r0_11))
                          · rcases e1 G with r0_3|b0_3
                            · exact Or.inl (fast9 75868567475745 0 1 4 11 10 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                            · exact Or.inr (fast10 186398984577025 0 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150858310378785 0 1 9 8 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 11649933329665 0 5 4 3 2 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                    · rcases e47 G with r5_11|b5_11
                      · rcases e8 G with r0_10|b0_10
                        · exact Or.inl (fast9 97858149906465 0 1 4 5 11 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_0 G r0_10))
                        · exact Or.inr (fast10 11648794715905 0 6 7 5 4 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 95084540535040 2 3 4 5 11 10 9 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_6 G b6_9) (b6_7 G) b7_8 (b8_2 G b2_8))
                  · exact Or.inr (fast10 654888485665 0 1 2 3 4 5 7 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_7 b7_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                · exact Or.inr (fast10 186398984577280 2 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
        · rcases e27 G with r2_11|b2_11
          · rcases e24 G with r2_8|b2_8
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 70885583292705 0 1 4 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
              · rcases e34 G with r3_10|b3_10
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 71022921606945 0 1 4 11 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e51 G with r6_11|b6_11
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 88477199108385 0 1 7 6 11 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                      · rcases e3 G with r0_5|b0_5
                        · exact Or.inl (fast9 129743187363105 0 1 7 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 87962914359585 0 1 4 5 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e23 G with r2_7|b2_7
                            · rcases e37 G with r4_7|b4_7
                              · exact Or.inl (fast9 113250855520545 0 1 4 7 6 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 111276604260385 0 1 9 8 10 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 5723486451745 0 1 9 8 10 5 3 2 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_3 G b3_5) (b3_2 G) b2_7 (b7_6 G) (b6_0 G b0_6))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e1 G with r0_3|b0_3
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 132302173016865 0 1 2 8 9 4 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e53 G with r7_9|b7_9
                              · exact Or.inl (fast9 132303783236385 0 1 2 8 9 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_7 G r7_9) r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                              · rcases e21 G with r2_5|b2_5
                                · exact Or.inl (fast9 113252118135585 0 1 2 5 4 11 10 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) r3_7 (r7_0 G r0_7))
                                · rcases e11 G with r1_3|b1_3
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 129743187363105 0 1 7 3 2 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 148797262947105 0 1 2 8 9 3 10 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_7 G r7_11) (r7_0 G r0_7))
                                      · rcases e22 G with r2_6|b2_6
                                        · exact Or.inl (fast9 75868567475745 0 1 4 11 10 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_2 G r2_10) r2_6 (r6_7 G) (r7_3 G r3_7) (r3_0 G r0_3))
                                        · exact Or.inr (fast10 111274140669985 0 1 9 8 10 11 6 2 3 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_5 (b5_0 G b0_5))
                                  · exact Or.inr (fast10 151320410862625 0 1 3 2 5 4 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                            · exact Or.inr (fast10 148668838838305 0 1 9 4 5 8 10 11 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_4 G b4_9) (b4_5 G) b5_8 b8_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) (b7_0 G b0_7))
                        · exact Or.inr (fast10 111274140147745 0 1 9 8 10 11 6 4 5 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_6 G b6_11) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_0 G b0_3))
                      · exact Or.inr (fast10 151320410866465 0 1 2 3 5 4 6 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                · rcases e21 G with r2_5|b2_5
                  · rcases e5 G with r0_7|b0_7
                    · exact Or.inl (fast9 129744792421665 0 1 4 5 2 10 11 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_3 G r3_11) r3_7 (r7_0 G r0_7))
                    · exact Or.inr (fast10 5723739676705 0 1 9 8 10 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 5721073215265 0 1 9 8 10 3 2 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_5 (b5_4 G) b4_6 (b6_0 G b0_6))
            · rcases e9 G with r0_11|b0_11
              · rcases e28 G with r3_4|b3_4
                · rcases e51 G with r6_11|b6_11
                  · exact Or.inl (fast9 131942838389025 0 1 4 3 7 6 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_3 G r3_4) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                  · exact Or.inr (fast10 167349280859425 0 1 9 8 2 3 5 10 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_10 (b10_11 G) (b11_6 G b6_11) (b6_0 G b0_6))
                · exact Or.inr (fast10 225930863905 0 1 9 8 2 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 186397323646465 0 6 4 5 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 111274189948705 0 1 9 8 10 11 2 3 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) b3_5 b5_6 (b6_0 G b0_6))
    · rcases e53 G with r7_9|b7_9
      · rcases e16 G with r1_8|b1_8
        · exact Or.inl (fast9 132230500346145 0 1 8 9 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
        · rcases e43 G with r5_7|b5_7
          · exact Or.inl (fast9 131942741928225 0 1 4 5 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
          · exact Or.inr (fast10 111341029752865 0 1 8 9 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) b9_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
      · rcases e10 G with r1_2|b1_2
        · rcases e11 G with r1_3|b1_3
          · rcases e24 G with r2_8|b2_8
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 70885583108385 0 1 3 11 7 6 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
              · rcases e17 G with r1_9|b1_9
                · rcases e1 G with r0_3|b0_3
                  · exact Or.inl (fast9 129967857898785 0 1 9 8 2 10 11 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) r2_10 (r10_11 G) (r11_7 G r7_11) (r7_3 G r3_7) (r3_0 G r0_3))
                  · exact Or.inr (fast10 95140407681025 0 3 5 4 11 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                · rcases e43 G with r5_7|b5_7
                  · exact Or.inl (fast9 131942741928225 0 1 4 5 7 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                  · exact Or.inr (fast10 111276605243425 0 1 9 8 10 11 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_7 (b7_6 G) (b6_0 G b0_6))
            · exact Or.inr (fast10 95084287893760 2 3 5 4 11 10 9 7 6 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) b6_8 (b8_2 G b2_8))
          · exact Or.inr (fast10 113802041700385 0 1 3 5 4 11 10 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
        · exact Or.inr (fast10 131980223464225 0 1 2 3 5 4 11 10 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_0 G b0_6))

theorem b910_345 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (b5_6 : G.blue 5 6) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (b5_10 : G.blue 5 10) (b6_8 : G.blue 6 8) (r1_4 : G.red 1 4) (b5_8 : G.blue 5 8) (b0_6 : G.blue 0 6) (b2_10 : G.blue 2 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e11 G with r1_3|b1_3
  · rcases e32 G with r3_8|b3_8
    · rcases e49 G with r6_9|b6_9
      · exact Or.inl (fast9 53220097427745 0 1 11 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
      · rcases e17 G with r1_9|b1_9
        · rcases e9 G with r0_11|b0_11
          · rcases e40 G with r4_10|b4_10
            · exact Or.inl (fast9 167486545146465 0 2 3 8 9 1 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_4 r4_10 (r10_11 G) (r11_0 G r0_11))
            · rcases e50 G with r6_10|b6_10
              · exact Or.inl (fast9 167350833795105 0 1 9 8 3 7 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_0 G r0_11))
              · rcases e47 G with r5_11|b5_11
                · exact Or.inl (fast9 158690460512865 0 2 3 8 9 1 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_4 (r4_5 G) r5_11 (r11_0 G r0_11))
                · rcases e37 G with r4_7|b4_7
                  · rcases e29 G with r3_5|b3_5
                    · exact Or.inl (fast9 158555166953505 0 1 9 8 3 5 4 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_7 r7_11 (r11_0 G r0_11))
                    · rcases e10 G with r1_2|b1_2
                      · rcases e18 G with r1_10|b1_10
                        · rcases e3 G with r0_5|b0_5
                          · exact Or.inl (fast9 105778343596065 0 1 9 8 3 11 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_7 G r7_11) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                          · rcases e53 G with r7_9|b7_9
                            · exact Or.inl (fast9 74111002904865 0 1 10 11 7 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_7 G r7_11) r7_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · rcases e13 G with r1_5|b1_5
                              · exact Or.inl (fast9 167126847795825 0 2 3 7 4 5 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) (r5_1 G r1_5) r1_10 (r10_11 G) (r11_0 G r0_11))
                              · exact Or.inr (fast10 7179477206305 0 1 5 3 2 10 8 9 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_0 G b0_6))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 158764540069665 0 1 4 7 8 9 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_0 G r0_11))
                            · exact Or.inr (fast10 3816520963105 0 1 10 2 3 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 3887118706465 0 1 10 4 5 3 2 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_4 G b4_10) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                      · exact Or.inr (fast10 8349589848865 0 1 2 3 5 4 10 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e1 G with r0_3|b0_3
                      · rcases e30 G with r3_6|b3_6
                        · rcases e18 G with r1_10|b1_10
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 158331090449025 0 2 3 6 7 5 4 1 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_1 G r1_4) r1_11 (r11_0 G r0_11))
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 158628292092705 0 1 2 9 8 3 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_3 G r3_8) r3_6 (r6_7 G) r7_11 (r11_0 G r0_11))
                              · rcases e6 G with r0_8|b0_8
                                · exact Or.inl (fast9 106142936085105 0 2 3 6 7 11 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_1 G r1_11) r1_9 (r9_8 G) (r8_0 G r0_8))
                                · exact Or.inr (fast10 113911966992385 0 6 7 4 5 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10) b2_9 (b9_8 G) (b8_0 G b0_8))
                          · rcases e57 G with r8_11|b8_11
                            · exact Or.inl (fast9 88185996609825 0 1 9 8 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) r8_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                            · exact Or.inr (fast10 109150595448865 0 1 10 9 8 11 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_9 G b9_10) (b9_8 G) b8_11 (b11_5 G b5_11) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                        · rcases e59 G with r9_11|b9_11
                          · rcases e24 G with r2_8|b2_8
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 158910904296225 0 1 2 6 7 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 (r6_7 G) (r7_3 G r3_7) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 158910841577505 0 1 4 5 7 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                · rcases e18 G with r1_10|b1_10
                                  · rcases e3 G with r0_5|b0_5
                                    · exact Or.inl (fast9 94559083704945 0 2 3 7 11 10 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_1 G r1_10) r1_4 (r4_5 G) (r5_0 G r0_5))
                                    · rcases e14 G with r1_6|b1_6
                                      · exact Or.inl (fast9 158910619080225 0 1 6 7 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                      · rcases e5 G with r0_7|b0_7
                                        · exact Or.inl (fast9 74039062202145 0 1 10 11 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 (r7_0 G r0_7))
                                        · exact Or.inr (fast10 129745115759905 0 1 6 3 2 10 11 5 4 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_7 (b7_0 G b0_7))
                                  · rcases e29 G with r3_5|b3_5
                                    · exact Or.inl (fast9 158909499397665 0 1 4 5 3 2 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 105915772799265 0 1 4 8 9 11 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 3951544456225 0 1 10 2 3 5 4 8 9 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_9 G) (b9_6 G b6_9) (b6_0 G b0_6))
                            · exact Or.inr (fast10 132603950997760 2 3 6 7 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                          · exact Or.inr (fast10 169905741963520 2 3 6 7 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
                      · exact Or.inr (fast10 4834429772545 0 3 2 10 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 4834429764385 0 1 2 10 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
          · rcases e37 G with r4_7|b4_7
            · rcases e29 G with r3_5|b3_5
              · rcases e23 G with r2_7|b2_7
                · exact Or.inl (fast9 225492556065 0 1 9 8 3 5 4 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_3 G r3_8) r3_5 (r5_4 G) r4_7 (r7_2 G r2_7) (r2_0 G r0_2))
                · rcases e2 G with r0_4|b0_4
                  · rcases e13 G with r1_5|b1_5
                    · rcases e50 G with r6_10|b6_10
                      · exact Or.inl (fast9 129743529937185 0 1 4 7 6 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e20 G with r2_4|b2_4
                        · rcases e8 G with r0_10|b0_10
                          · exact Or.inl (fast9 150634975610145 0 1 5 3 2 4 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_3 G r3_5) (r3_2 G) r2_4 r4_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 88404385827105 0 1 4 7 11 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 113251043281185 0 1 5 4 7 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                              · exact Or.inr (fast10 74039489470720 2 3 10 11 9 8 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7))
                        · exact Or.inr (fast10 186398131160065 0 6 7 2 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_2 G b2_7) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186180225206305 0 1 5 8 9 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186180225337345 0 4 5 8 9 6 7 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_2 G b2_7) b2_10 (b10_11 G) (b11_0 G b0_11))
              · rcases e53 G with r7_9|b7_9
                · rcases e14 G with r1_6|b1_6
                  · rcases e28 G with r3_4|b3_4
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 129743496513825 0 1 6 7 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 123146433038625 0 1 6 7 4 5 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 435680723745 0 1 2 3 8 9 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                            · rcases e21 G with r2_5|b2_5
                              · exact Or.inl (fast9 362396727585 0 1 3 8 9 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_8 (r8_9 G) (r9_7 G r7_9) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                              · rcases e25 G with r2_9|b2_9
                                · exact Or.inl (fast9 580945013025 0 1 6 7 4 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_4 G r4_7) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · exact Or.inr (fast10 186332899137025 0 6 4 5 3 2 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 185851947926305 0 1 2 3 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186105267124225 0 6 8 9 5 4 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 186178299000865 0 1 6 8 9 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186114663020545 0 6 7 9 8 5 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) b7_9 (b9_8 G) (b8_5 G b5_8) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e10 G with r1_2|b1_2
              · rcases e25 G with r2_9|b2_9
                · rcases e14 G with r1_6|b1_6
                  · exact Or.inl (fast9 88541874907425 0 1 6 7 11 3 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_3 G r3_11) r3_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · exact Or.inr (fast10 186398416371745 0 1 6 7 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 186325115602945 0 6 7 4 5 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_8 (b8_9 G) (b9_2 G b2_9) b2_10 (b10_11 G) (b11_0 G b0_11))
              · exact Or.inr (fast10 4834429764385 0 1 2 10 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
        · rcases e29 G with r3_5|b3_5
          · rcases e41 G with r4_11|b4_11
            · rcases e23 G with r2_7|b2_7
              · rcases e50 G with r6_10|b6_10
                · exact Or.inl (fast9 75868282259745 0 1 4 11 10 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                · rcases e5 G with r0_7|b0_7
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 129744524097825 0 1 3 5 4 10 11 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_7 G r7_11) (r7_2 G r2_7) (r2_0 G r0_2))
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 52778828589345 0 1 11 4 5 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                      · exact Or.inr (fast10 7920093141025 0 1 9 8 5 4 10 2 3 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_0 G b0_6))
                  · rcases e30 G with r3_6|b3_6
                    · exact Or.inl (fast9 52778828589345 0 1 11 4 5 3 6 7 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) r3_6 (r6_7 G) (r7_2 G r2_7) (r2_0 G r0_2))
                    · exact Or.inr (fast10 6823248693025 0 1 9 8 5 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150634976588385 0 2 3 5 4 1 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                · exact Or.inr (fast10 11220725139745 0 1 9 8 5 4 6 7 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_2 G b2_7) b2_10 (b10_0 G b0_10))
            · rcases e1 G with r0_3|b0_3
              · rcases e52 G with r7_8|b7_8
                · rcases e37 G with r4_7|b4_7
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 27787483425 0 1 4 5 3 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_3 G r3_5) r3_8 (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                    · exact Or.inr (fast10 132164907043105 0 1 9 8 5 4 11 10 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) b2_6 (b6_0 G b0_6))
                  · exact Or.inr (fast10 129968299835425 0 1 9 8 5 10 11 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_5 G b5_8) b5_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 113492804042785 0 1 9 5 4 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
              · exact Or.inr (fast10 132147626551585 0 1 9 6 5 4 11 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 5721073219105 0 1 9 8 10 2 3 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_0 G b0_6))
    · rcases e47 G with r5_11|b5_11
      · rcases e37 G with r4_7|b4_7
        · rcases e18 G with r1_10|b1_10
          · exact Or.inl (fast9 73669163780385 0 1 10 11 5 4 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_10 (r10_11 G) (r11_5 G r5_11) (r5_4 G) r4_7 (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
          · exact Or.inr (fast10 3805517796385 0 1 10 2 3 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
        · rcases e10 G with r1_2|b1_2
          · rcases e51 G with r6_11|b6_11
            · exact Or.inl (fast9 87962914359585 0 1 4 5 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
            · exact Or.inr (fast10 169614572396800 2 3 8 9 5 4 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) b6_11 (b11_10 G) (b10_2 G b2_10))
          · exact Or.inr (fast10 436383269665 0 1 2 3 8 9 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
      · rcases e10 G with r1_2|b1_2
        · rcases e17 G with r1_9|b1_9
          · rcases e53 G with r7_9|b7_9
            · rcases e16 G with r1_8|b1_8
              · rcases e18 G with r1_10|b1_10
                · rcases e9 G with r0_11|b0_11
                  · exact Or.inl (fast9 167496208364145 0 2 3 7 9 8 1 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 r7_9 (r9_8 G) (r8_1 G r1_8) r1_10 (r10_11 G) (r11_0 G r0_11))
                  · exact Or.inr (fast10 186186870257665 0 6 4 5 9 8 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 3805517796385 0 1 10 2 3 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 129755433747745 0 1 8 3 2 10 11 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_0 G b0_6))
            · exact Or.inr (fast10 169614005182720 2 3 8 9 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_9 G) (b9_7 G b7_9) (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_2 G b2_10))
          · exact Or.inr (fast10 7920096466465 0 1 9 8 3 2 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
        · exact Or.inr (fast10 8130549859105 0 1 2 3 8 9 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
  · exact Or.inr (fast10 6004541043745 0 1 3 2 10 8 9 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_0 G b0_6))

theorem b910_346 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (b5_6 : G.blue 5 6) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (b5_10 : G.blue 5 10) (b6_8 : G.blue 6 8) (b1_4 : G.blue 1 4) (r7_8 : G.red 7 8) (r3_9 : G.red 3 9) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e26 G with r2_10|b2_10
    · exact Or.inl (fast9 167487350007585 0 1 7 8 9 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
    · rcases e1 G with r0_3|b0_3
      · rcases e50 G with r6_10|b6_10
        · exact Or.inl (fast9 57756119765025 0 1 11 10 6 7 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) r7_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
        · rcases e7 G with r0_9|b0_9
          · rcases e40 G with r4_10|b4_10
            · rcases e44 G with r5_8|b5_8
              · exact Or.inl (fast9 148452060598305 0 1 7 8 5 4 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_5 G r5_8) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
              · rcases e38 G with r4_8|b4_8
                · exact Or.inl (fast9 167495940390945 0 1 7 3 9 8 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_9 (r9_8 G) (r8_4 G r4_8) r4_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e21 G with r2_5|b2_5
                  · exact Or.inl (fast9 167126579496225 0 1 7 3 2 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                  · rcases e43 G with r5_7|b5_7
                    · exact Or.inl (fast9 129743181941025 0 1 7 5 4 10 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_10 (r10_11 G) (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 75867115391265 0 1 7 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e27 G with r2_11|b2_11
                          · exact Or.inl (fast9 53221238264865 0 1 11 2 3 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_2 G r2_11) (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · exact Or.inr (fast10 186398446854400 2 3 5 7 6 4 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 b5_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e29 G with r3_5|b3_5
                          · exact Or.inl (fast9 75867115391265 0 1 7 11 10 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 8285164099105 0 1 4 5 3 2 10 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                        · exact Or.inr (fast10 10475598656545 0 1 3 2 5 4 8 9 10 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_6 G b6_10) (b6_0 G b0_6))
            · rcases e22 G with r2_6|b2_6
              · exact Or.inl (fast9 53431372891425 0 1 11 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) r7_8 (r8_9 G) (r9_0 G r0_9))
              · rcases e8 G with r0_10|b0_10
                · exact Or.inl (fast9 150931056374385 0 2 3 9 8 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7) r1_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e29 G with r3_5|b3_5
                  · rcases e41 G with r4_11|b4_11
                    · exact Or.inl (fast9 158691264847905 0 1 7 8 9 3 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) r3_5 (r5_4 G) r4_11 (r11_0 G r0_11))
                    · rcases e11 G with r1_3|b1_3
                      · rcases e10 G with r1_2|b1_2
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 158361892307745 0 1 2 3 5 4 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_11 (r11_0 G r0_11))
                          · rcases e39 G with r4_9|b4_9
                            · exact Or.inl (fast9 158774208049185 0 1 3 5 4 9 8 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_0 G r0_11))
                            · rcases e34 G with r3_10|b3_10
                              · exact Or.inl (fast9 111705388499745 0 1 2 3 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 11364605335585 0 1 4 5 9 8 6 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) b3_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 169758657348385 0 1 2 6 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 11583618429985 0 1 3 2 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 11648073160225 0 1 4 5 3 2 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 b6_8 (b8_9 G) b9_10 (b10_0 G b0_10))
          · rcases e29 G with r3_5|b3_5
            · rcases e30 G with r3_6|b3_6
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 167126646607905 0 1 7 6 3 5 4 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) r4_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 361590327585 0 1 7 8 9 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e38 G with r4_8|b4_8
                      · exact Or.inl (fast9 158347666225185 0 1 7 8 4 5 3 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_4 G r4_8) (r4_5 G) (r5_3 G r3_5) (r3_2 G) r2_11 (r11_0 G r0_11))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e41 G with r4_11|b4_11
                          · exact Or.inl (fast9 140738367543585 0 1 7 6 3 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_5 (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
                          · rcases e43 G with r5_7|b5_7
                            · rcases e20 G with r2_4|b2_4
                              · exact Or.inl (fast9 158331090450465 0 1 3 6 7 5 4 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_11 (r11_0 G r0_11))
                              · rcases e34 G with r3_10|b3_10
                                · exact Or.inl (fast9 148795652335905 0 1 7 8 9 3 10 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) r3_10 (r10_11 G) (r11_2 G r2_11) (r2_0 G r0_2))
                                · rcases e22 G with r2_6|b2_6
                                  · exact Or.inl (fast9 158627755210785 0 1 3 9 8 7 6 2 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) r2_11 (r11_0 G r0_11))
                                  · exact Or.inr (fast10 9522030802465 0 1 4 5 6 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · exact Or.inr (fast10 76594171543585 0 1 4 11 10 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                        · exact Or.inr (fast10 6223549576225 0 1 3 2 10 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                    · rcases e11 G with r1_3|b1_3
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 53147938605345 0 1 11 3 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                        · exact Or.inr (fast10 132667333084705 0 1 4 5 6 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 6223549576225 0 1 3 2 10 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_4 G b4_10) (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 9522030798625 0 1 4 5 6 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 8422569498145 0 1 4 5 3 2 10 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_10 (b10_6 G b6_10) b6_8 (b8_9 G) (b9_0 G b0_9))
      · exact Or.inr (fast10 9302987483425 0 1 4 5 6 8 9 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
  · rcases e22 G with r2_6|b2_6
    · exact Or.inl (fast9 53147938605345 0 1 11 3 9 8 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
    · rcases e26 G with r2_10|b2_10
      · exact Or.inl (fast9 132302977919265 0 1 7 8 9 3 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_3 G r3_9) r3_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
      · exact Or.inr (fast10 186186954115105 0 1 4 5 9 8 6 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) b2_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_347 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (b5_6 : G.blue 5 6) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (b5_10 : G.blue 5 10) (b6_8 : G.blue 6 8) (b1_4 : G.blue 1 4) (r7_8 : G.red 7 8) (b3_9 : G.blue 3 9) (r0_10 : G.red 0 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e10 G with r1_2|b1_2
  · rcases e7 G with r0_9|b0_9
    · exact Or.inl (fast9 150784490632785 0 9 8 7 1 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_7 G r7_8) (r7_1 G r1_7) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
    · rcases e22 G with r2_6|b2_6
      · rcases e1 G with r0_3|b0_3
        · rcases e59 G with r9_11|b9_11
          · exact Or.inl (fast9 151141241340705 0 1 2 3 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
          · rcases e43 G with r5_7|b5_7
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 97858153366305 0 1 2 3 11 7 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_10 (r10_0 G r0_10))
              · rcases e41 G with r4_11|b4_11
                · exact Or.inl (fast9 150634441949985 0 1 2 3 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e28 G with r3_4|b3_4
                  · exact Or.inl (fast9 150634978689825 0 1 2 3 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e23 G with r2_7|b2_7
                    · rcases e24 G with r2_8|b2_8
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 151004406350625 0 1 2 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 150858310378785 0 1 9 8 2 3 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e39 G with r4_9|b4_9
                              · exact Or.inl (fast9 362932507425 0 1 2 8 9 4 5 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_7 (r7_3 G r3_7) (r3_0 G r0_3))
                              · rcases e53 G with r7_9|b7_9
                                · exact Or.inl (fast9 150995480900385 0 1 2 8 9 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e6 G with r0_8|b0_8
                                  · rcases e38 G with r4_8|b4_8
                                    · exact Or.inl (fast9 88001203421985 0 1 2 3 11 7 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_0 G r0_8))
                                    · rcases e16 G with r1_8|b1_8
                                      · exact Or.inl (fast9 150647672435745 0 1 8 2 6 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) r2_6 (r6_7 G) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 93061614272545 0 1 8 10 11 4 5 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_0 G b0_9))
                                  · exact Or.inr (fast10 151158777905185 0 1 4 5 6 7 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                            · exact Or.inr (fast10 113630494523425 0 1 4 5 9 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                      · rcases e13 G with r1_5|b1_5
                        · exact Or.inl (fast9 150634253809185 0 1 5 7 6 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 167843030390305 0 1 5 4 3 2 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                    · exact Or.inr (fast10 113630494531840 2 3 4 5 9 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
            · exact Or.inr (fast10 167844474191905 0 1 4 5 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
        · rcases e27 G with r2_11|b2_11
          · rcases e51 G with r6_11|b6_11
            · rcases e17 G with r1_9|b1_9
              · exact Or.inl (fast9 150857773508385 0 1 9 8 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e41 G with r4_11|b4_11
                · rcases e26 G with r2_10|b2_10
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 123146755130145 0 1 2 3 7 6 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · rcases e13 G with r1_5|b1_5
                      · exact Or.inl (fast9 87962946922785 0 1 5 4 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e23 G with r2_7|b2_7
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 151004406350625 0 1 2 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e29 G with r3_5|b3_5
                            · exact Or.inl (fast9 150634173518625 0 1 2 7 3 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 150931056390945 0 1 2 9 8 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 150634441949985 0 1 2 3 7 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 581267859745 0 1 4 5 7 6 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 371636545825 0 1 4 5 9 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 9302987483425 0 1 4 5 6 8 9 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                · rcases e23 G with r2_7|b2_7
                  · rcases e21 G with r2_5|b2_5
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 94558814161185 0 1 7 3 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 87962918929185 0 1 2 3 11 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                          · rcases e28 G with r3_4|b3_4
                            · exact Or.inl (fast9 150634978689825 0 1 2 3 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e24 G with r2_8|b2_8
                              · rcases e39 G with r4_9|b4_9
                                · exact Or.inl (fast9 53293033589025 0 1 11 7 5 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                · rcases e49 G with r6_9|b6_9
                                  · exact Or.inl (fast9 151004406350625 0 1 2 6 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                  · rcases e26 G with r2_10|b2_10
                                    · rcases e38 G with r4_8|b4_8
                                      · exact Or.inl (fast9 150660746380065 0 1 2 5 4 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_8 (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e59 G with r9_11|b9_11
                                        · exact Or.inl (fast9 151141241340705 0 1 2 3 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e20 G with r2_4|b2_4
                                          · exact Or.inl (fast9 150634709152545 0 1 2 4 5 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e16 G with r1_8|b1_8
                                            · exact Or.inl (fast9 150647705981985 0 1 8 2 3 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_2 G r2_8) (r2_3 G) r3_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                            · exact Or.inr (fast10 130030140696865 0 1 8 9 5 10 11 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_5 G b5_9) b5_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                                    · exact Or.inr (fast10 9302987483425 0 1 4 5 6 8 9 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 (b8_9 G) b9_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 76381704923425 0 1 4 11 10 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                        · exact Or.inr (fast10 76594171543585 0 1 4 11 10 5 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
                    · exact Or.inr (fast10 76373117085985 0 1 4 11 10 8 9 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5) (b2_3 G) (b3_0 G b0_3))
                  · exact Or.inr (fast10 371636545825 0 1 4 5 9 8 6 7 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7) (b2_3 G) (b3_0 G b0_3))
            · exact Or.inr (fast10 113902621007905 0 1 4 5 6 11 10 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_0 G b0_3))
          · exact Or.inr (fast10 148459927873825 0 1 4 5 6 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
      · rcases e47 G with r5_11|b5_11
        · rcases e34 G with r3_10|b3_10
          · rcases e37 G with r4_7|b4_7
            · exact Or.inl (fast9 150634442933025 0 1 2 3 7 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e51 G with r6_11|b6_11
              · rcases e1 G with r0_3|b0_3
                · rcases e25 G with r2_9|b2_9
                  · exact Or.inl (fast9 150931056390945 0 1 2 9 8 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 141099078684705 0 1 7 8 9 4 5 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) r5_11 (r11_3 G r3_11) (r3_0 G r0_3))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e17 G with r1_9|b1_9
                        · exact Or.inl (fast9 123370083485985 0 1 9 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 158356795245345 0 1 2 3 7 8 4 5 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_4 G r4_8) (r4_5 G) r5_11 (r11_0 G r0_11))
                          · rcases e59 G with r9_11|b9_11
                            · exact Or.inl (fast9 151141241340705 0 1 2 3 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 150656295912225 0 1 2 3 8 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_7 G r7_8) (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 167827264119040 2 3 8 6 7 4 5 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
                      · exact Or.inr (fast10 186367309215265 0 1 4 5 6 2 3 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 5940078422305 0 1 4 5 10 9 8 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_6 G b6_8) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 111737991043105 0 1 4 5 10 11 6 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_2 G b2_6) (b2_3 G) b3_9 (b9_0 G b0_9))
          · exact Or.inr (fast10 9522030802465 0 1 4 5 6 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
        · rcases e11 G with r1_3|b1_3
          · rcases e43 G with r5_7|b5_7
            · rcases e4 G with r0_6|b0_6
              · rcases e34 G with r3_10|b3_10
                · rcases e27 G with r2_11|b2_11
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 5499864367905 0 1 2 3 10 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_10 (r10_4 G r4_10) (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                    · rcases e25 G with r2_9|b2_9
                      · exact Or.inl (fast9 150931056390945 0 1 2 9 8 7 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 150634978689825 0 1 2 3 4 5 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e59 G with r9_11|b9_11
                          · exact Or.inl (fast9 151141241340705 0 1 2 3 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e17 G with r1_9|b1_9
                              · exact Or.inl (fast9 150857773508385 0 1 9 8 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e24 G with r2_8|b2_8
                                · exact Or.inl (fast9 92391339996705 0 1 3 10 11 2 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_2 G r2_11) r2_8 (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                                · exact Or.inr (fast10 95275263957025 0 1 4 5 11 10 8 2 3 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_9 (b9_0 G b0_9))
                            · exact Or.inr (fast10 113630494523425 0 1 4 5 9 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                  · exact Or.inr (fast10 132667333084705 0 1 4 5 6 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 9522030802465 0 1 4 5 6 2 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 6004536477985 0 1 4 5 10 8 9 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_6 (b6_0 G b0_6))
            · exact Or.inr (fast10 132668660580385 0 1 4 6 7 5 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
          · exact Or.inr (fast10 9522034127905 0 1 3 2 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
  · rcases e51 G with r6_11|b6_11
    · rcases e41 G with r4_11|b4_11
      · rcases e4 G with r0_6|b0_6
        · rcases e21 G with r2_5|b2_5
          · exact Or.inl (fast9 140738451424545 0 1 7 3 2 5 4 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_0 G r0_6))
          · rcases e25 G with r2_9|b2_9
            · exact Or.inl (fast9 141099221939745 0 1 7 8 9 2 3 11 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_6 G r6_11) (r6_0 G r0_6))
            · rcases e9 G with r0_11|b0_11
              · rcases e5 G with r0_7|b0_7
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 123163293157665 0 1 7 8 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e39 G with r4_9|b4_9
                    · exact Or.inl (fast9 123506885298465 0 1 7 8 9 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                    · rcases e54 G with r7_10|b7_10
                      · rcases e29 G with r3_5|b3_5
                        · exact Or.inl (fast9 87961810405665 0 1 7 6 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 87962913376545 0 1 5 4 11 6 7 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_6 G r6_11) (r6_7 G) (r7_3 G r3_7) (r3_2 G) (r2_0 G r0_2))
                          · rcases e17 G with r1_9|b1_9
                            · exact Or.inl (fast9 123370083485985 0 1 9 8 7 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e49 G with r6_9|b6_9
                              · exact Or.inl (fast9 123506985568545 0 1 7 8 9 6 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) r6_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                              · rcases e43 G with r5_7|b5_7
                                · rcases e34 G with r3_10|b3_10
                                  · exact Or.inl (fast9 113250507524385 0 1 7 5 4 11 10 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) (r2_0 G r0_2))
                                  · rcases e59 G with r9_11|b9_11
                                    · rcases e2 G with r0_4|b0_4
                                      · exact Or.inl (fast9 70739999404545 0 2 3 11 9 8 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_5 G r5_7) (r5_4 G) (r4_0 G r0_4))
                                      · exact Or.inr (fast10 6004508607265 0 1 2 3 10 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                                    · exact Or.inr (fast10 92801503670800 1 2 3 10 11 9 8 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                                · rcases e7 G with r0_9|b0_9
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 93013690823265 0 2 3 10 11 1 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11) r1_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                                    · exact Or.inr (fast10 4834113237520 1 2 3 10 8 9 6 7 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_5 G b5_7) (b5_4 G) (b4_1 G b1_4))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e59 G with r9_11|b9_11
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 115810303510305 0 1 7 8 9 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_0 G r0_10))
                                        · exact Or.inr (fast10 6223548597025 0 1 2 3 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_10 (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                                      · exact Or.inr (fast10 167844474191905 0 1 4 5 7 6 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_0 G b0_9))
                                    · exact Or.inr (fast10 76592292758305 0 1 2 11 10 5 4 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_6 b6_8 (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 9094435582480 1 2 3 9 8 6 7 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_5 G b5_10) (b5_4 G) (b4_1 G b1_4))
                · exact Or.inr (fast10 8068792337185 0 1 2 3 9 8 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) b5_6 (b6_7 G) (b7_0 G b0_7))
              · exact Or.inr (fast10 186186958127905 0 1 2 3 9 8 6 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_0 G b0_11))
        · exact Or.inr (fast10 8066125349665 0 1 2 3 9 8 10 5 4 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) (b5_4 G) b4_6 (b6_0 G b0_6))
      · rcases e5 G with r0_7|b0_7
        · rcases e3 G with r0_5|b0_5
          · rcases e39 G with r4_9|b4_9
            · exact Or.inl (fast9 53284716429345 0 1 11 3 7 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
            · rcases e30 G with r3_6|b3_6
              · rcases e20 G with r2_4|b2_4
                · exact Or.inl (fast9 87961812625185 0 1 7 6 11 3 2 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) (r5_0 G r0_5))
                · rcases e23 G with r2_7|b2_7
                  · rcases e40 G with r4_10|b4_10
                    · exact Or.inl (fast9 113250512950305 0 1 7 2 3 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) (r2_3 G) r3_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                    · rcases e49 G with r6_9|b6_9
                      · exact Or.inl (fast9 150994776256545 0 1 7 8 9 6 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_6 G r6_9) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e17 G with r1_9|b1_9
                          · exact Or.inl (fast9 158554489124385 0 1 9 8 7 2 3 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_2 G r2_7) (r2_3 G) r3_6 r6_11 (r11_0 G r0_11))
                          · rcases e34 G with r3_10|b3_10
                            · rcases e25 G with r2_9|b2_9
                              · exact Or.inl (fast9 158691391206945 0 1 7 8 9 2 3 6 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_6 r6_11 (r11_0 G r0_11))
                              · rcases e37 G with r4_7|b4_7
                                · exact Or.inl (fast9 52778514273825 0 1 11 6 3 2 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) r2_7 (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                                · rcases e4 G with r0_6|b0_6
                                  · rcases e59 G with r9_11|b9_11
                                    · exact Or.inl (fast9 105914816301345 0 1 7 8 9 11 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) r9_11 (r11_6 G r6_11) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 94558881871905 0 1 7 6 11 10 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_5 (r5_0 G r0_5))
                                      · exact Or.inr (fast10 150858136756480 2 3 9 8 6 7 4 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_4 G b4_7) b4_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5))
                                  · exact Or.inr (fast10 8066126332705 0 1 2 3 9 8 10 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_4 G b4_10) (b4_5 G) b5_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 93084968170000 1 2 3 10 11 4 5 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_1 G b1_9))
                        · exact Or.inr (fast10 186161172005665 0 1 2 3 9 6 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                  · exact Or.inr (fast10 113493055709440 2 3 9 5 4 11 10 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_2 G b2_7))
              · rcases e9 G with r0_11|b0_11
                · rcases e7 G with r0_9|b0_9
                  · rcases e54 G with r7_10|b7_10
                    · rcases e24 G with r2_8|b2_8
                      · exact Or.inl (fast9 88614637692705 0 1 7 6 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                      · rcases e43 G with r5_7|b5_7
                        · rcases e38 G with r4_8|b4_8
                          · exact Or.inl (fast9 53430742106145 0 1 11 3 7 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                          · rcases e20 G with r2_4|b2_4
                            · exact Or.inl (fast9 150633902863905 0 1 7 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 76521016406625 0 2 3 11 10 1 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_7 r7_8 (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 169758657360400 1 2 3 6 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_1 G b1_10))
                        · exact Or.inr (fast10 132603950014720 2 3 6 7 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_5 G b5_7) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                    · exact Or.inr (fast10 7178309743120 1 2 3 6 7 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4))
                  · exact Or.inr (fast10 9522034131745 0 1 2 3 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 186367312544545 0 1 2 3 6 4 5 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_0 G b0_11))
          · exact Or.inr (fast10 148803448029985 0 1 2 3 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
        · exact Or.inr (fast10 8068792337185 0 1 2 3 9 8 10 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_5 G b5_10) b5_6 (b6_7 G) (b7_0 G b0_7))
    · exact Or.inr (fast10 132237858845200 1 2 3 9 8 6 11 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) b6_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) (b4_1 G b1_4))

theorem b910_348 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (b5_6 : G.blue 5 6) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (b5_10 : G.blue 5 10) (b6_8 : G.blue 6 8) (b1_4 : G.blue 1 4) (r7_8 : G.red 7 8) (b3_9 : G.blue 3 9) (b0_10 : G.blue 0 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e23 G with r2_7|b2_7
  · rcases e21 G with r2_5|b2_5
    · rcases e26 G with r2_10|b2_10
      · rcases e39 G with r4_9|b4_9
        · exact Or.inl (fast9 53211432421665 0 1 11 7 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
        · rcases e30 G with r3_6|b3_6
          · rcases e2 G with r0_4|b0_4
            · exact Or.inl (fast9 94558814291745 0 1 7 3 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) (r4_0 G r0_4))
            · rcases e11 G with r1_3|b1_3
              · rcases e40 G with r4_10|b4_10
                · exact Or.inl (fast9 94559082592545 0 1 3 7 11 10 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                · rcases e7 G with r0_9|b0_9
                  · exact Or.inl (fast9 111705388495905 0 1 3 2 10 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_10 (r10_11 G) (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e57 G with r8_11|b8_11
                    · exact Or.inl (fast9 131968574437665 0 1 3 6 7 8 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_6 (r6_7 G) r7_8 r8_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 52778261498145 0 1 11 3 6 7 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                      · exact Or.inr (fast10 169841350869025 0 1 4 7 6 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e25 G with r2_9|b2_9
                · exact Or.inl (fast9 53358073235745 0 1 11 3 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) r3_6 (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · exact Or.inr (fast10 11364610880545 0 1 3 2 9 8 6 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_9 (b9_8 G) (b8_6 G b6_8) (b6_4 G b4_6) (b4_5 G) b5_10 (b10_0 G b0_10))
          · rcases e37 G with r4_7|b4_7
            · rcases e9 G with r0_11|b0_11
              · rcases e17 G with r1_9|b1_9
                · exact Or.inl (fast9 167350447925025 0 1 9 8 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_7 G r7_8) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                · rcases e57 G with r8_11|b8_11
                  · rcases e7 G with r0_9|b0_9
                    · exact Or.inl (fast9 130396012430625 0 1 7 3 2 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 123515541948705 0 1 7 6 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                        · rcases e25 G with r2_9|b2_9
                          · exact Or.inl (fast9 158845881288225 0 1 7 4 5 2 9 8 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) r2_9 (r9_8 G) r8_11 (r11_0 G r0_11))
                          · exact Or.inr (fast10 11583615100705 0 1 4 5 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 151320376076065 0 1 4 5 6 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                  · exact Or.inr (fast10 169840275054625 0 1 4 5 6 3 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_3 G b3_6) b3_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
              · exact Or.inr (fast10 186332949471265 0 1 4 5 6 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_3 G b3_6) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e27 G with r2_11|b2_11
              · rcases e10 G with r1_2|b1_2
                · rcases e9 G with r0_11|b0_11
                  · rcases e25 G with r2_9|b2_9
                    · rcases e11 G with r1_3|b1_3
                      · exact Or.inl (fast9 167560632874785 0 1 3 7 8 9 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · exact Or.inr (fast10 11584943829025 0 1 3 6 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 11583615100705 0 1 4 5 6 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_3 G b3_6) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 186332949471265 0 1 4 5 6 3 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_3 G b3_6) b3_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 11583618433825 0 1 2 3 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 169758649710625 0 1 4 6 8 9 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
      · exact Or.inr (fast10 11502010730785 0 1 4 5 6 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_0 G b0_10))
    · rcases e5 G with r0_7|b0_7
      · rcases e41 G with r4_11|b4_11
        · rcases e22 G with r2_6|b2_6
          · rcases e14 G with r1_6|b1_6
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 140739961377825 0 1 6 2 3 5 4 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_0 G r0_7))
              · rcases e54 G with r7_10|b7_10
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 87963483793185 0 1 5 4 11 3 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_0 G r0_7))
                  · rcases e3 G with r0_5|b0_5
                    · exact Or.inl (fast9 123146973238305 0 1 6 2 3 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_7 r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · rcases e26 G with r2_10|b2_10
                      · rcases e7 G with r0_9|b0_9
                        · exact Or.inl (fast9 106207880696865 0 1 6 2 3 11 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_7 G r7_11) r7_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e49 G with r6_9|b6_9
                          · exact Or.inl (fast9 123443316033825 0 1 6 9 8 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 105555591386145 0 1 6 2 3 11 4 5 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) r5_7 (r7_0 G r0_7))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e59 G with r9_11|b9_11
                                · exact Or.inl (fast9 106070978614305 0 1 6 2 3 11 9 8 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_7 G r7_8) (r7_0 G r0_7))
                                · exact Or.inr (fast10 169906058493985 0 1 4 5 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                              · exact Or.inr (fast10 132667249219105 0 1 4 5 3 2 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 11502010730785 0 1 4 5 6 8 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 11440052457505 0 1 4 5 3 9 8 6 7 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 11583582664225 0 1 6 4 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 11583615104545 0 1 4 5 6 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
        · rcases e11 G with r1_3|b1_3
          · rcases e6 G with r0_8|b0_8
            · rcases e22 G with r2_6|b2_6
              · rcases e54 G with r7_10|b7_10
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 76456440901665 0 1 3 11 10 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_10 G) (r10_7 G r7_10) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                  · rcases e14 G with r1_6|b1_6
                    · exact Or.inl (fast9 113290550203425 0 1 6 2 3 11 10 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_2 G r2_6) (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) r7_8 (r8_0 G r0_8))
                    · exact Or.inr (fast10 11583582664225 0 1 6 4 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 148659113632000 2 3 9 8 6 7 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) b7_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_2 G b2_5))
              · exact Or.inr (fast10 11583615104545 0 1 4 5 6 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 76527733802785 0 1 4 11 10 5 2 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_0 G b0_8))
          · exact Or.inr (fast10 11648074396705 0 1 3 2 5 4 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_8 (b8_9 G) b9_10 (b10_0 G b0_10))
      · exact Or.inr (fast10 518235841825 0 1 4 5 2 3 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
  · exact Or.inr (fast10 11615290492705 0 1 4 5 6 7 2 3 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_2 G b2_7) (b2_3 G) b3_9 b9_10 (b10_0 G b0_10))

theorem b910_349 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (b5_6 : G.blue 5 6) (r3_7 : G.red 3 7) (b9_10 : G.blue 9 10) (b5_10 : G.blue 5 10) (b6_8 : G.blue 6 8) (b1_4 : G.blue 1 4) (b7_8 : G.blue 7 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e9 G with r0_11|b0_11
  · rcases e22 G with r2_6|b2_6
    · rcases e59 G with r9_11|b9_11
      · rcases e1 G with r0_3|b0_3
        · rcases e16 G with r1_8|b1_8
          · exact Or.inl (fast9 88250706323745 0 1 8 9 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) r9_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
          · rcases e32 G with r3_8|b3_8
            · exact Or.inl (fast9 158910367425825 0 1 7 6 2 3 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_0 G r0_11))
            · rcases e41 G with r4_11|b4_11
              · rcases e13 G with r1_5|b1_5
                · exact Or.inl (fast9 87962946922785 0 1 5 4 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                · rcases e8 G with r0_10|b0_10
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 150633905079585 0 1 7 3 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e7 G with r0_9|b0_9
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 151140704470305 0 1 7 3 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                        · rcases e11 G with r1_3|b1_3
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 158331376776225 0 1 3 2 6 7 5 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_0 G r0_11))
                            · rcases e44 G with r5_8|b5_8
                              · exact Or.inl (fast9 88614846738465 0 1 3 7 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                              · rcases e29 G with r3_5|b3_5
                                · exact Or.inl (fast9 105555134069025 0 1 3 5 4 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                                · rcases e18 G with r1_10|b1_10
                                  · exact Or.inl (fast9 149053954335585 0 3 2 6 7 1 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_6 (r6_7 G) (r7_1 G r1_7) r1_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e57 G with r8_11|b8_11
                                      · exact Or.inl (fast9 123799831852065 0 1 3 2 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                      · rcases e5 G with r0_7|b0_7
                                        · rcases e53 G with r7_9|b7_9
                                          · exact Or.inl (fast9 151115823854625 0 1 3 2 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                                          · exact Or.inr (fast10 167651451347200 2 3 5 4 6 7 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8))
                                        · exact Or.inr (fast10 130123168940065 0 1 4 5 9 10 11 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 169351973074960 1 4 5 6 7 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_1 G b1_10))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 115449530775585 0 1 7 5 4 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                              · rcases e51 G with r6_11|b6_11
                                · rcases e2 G with r0_4|b0_4
                                  · rcases e44 G with r5_8|b5_8
                                    · exact Or.inl (fast9 88614578307105 0 1 7 3 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                                    · rcases e29 G with r3_5|b3_5
                                      · exact Or.inl (fast9 131942206294305 0 1 7 3 5 4 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_5 (r5_4 G) r4_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                                      · rcases e47 G with r5_11|b5_11
                                        · exact Or.inl (fast9 123146217276705 0 1 7 3 2 6 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_11 (r11_5 G r5_11) (r5_4 G) (r4_0 G r0_4))
                                        · rcases e6 G with r0_8|b0_8
                                          · exact Or.inl (fast9 123734618817825 0 1 7 3 2 6 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_6 r6_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                          · exact Or.inr (fast10 132604236070945 0 1 4 6 7 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                  · exact Or.inr (fast10 444686021665 0 1 3 2 5 9 8 7 6 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_0 G b0_4))
                                · exact Or.inr (fast10 132602925490960 1 3 2 5 4 6 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_1 G b1_8))
                            · exact Or.inr (fast10 4769438049040 1 3 2 10 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_1 G b1_5))
                      · rcases e28 G with r3_4|b3_4
                        · exact Or.inl (fast9 150633965905185 0 1 7 6 2 3 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                        · exact Or.inr (fast10 728120902945 0 1 4 3 2 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_5 b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e21 G with r2_5|b2_5
                      · exact Or.inl (fast9 140738367558945 0 1 7 6 2 5 4 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_0 G r0_3))
                      · rcases e33 G with r3_9|b3_9
                        · rcases e26 G with r2_10|b2_10
                          · exact Or.inl (fast9 130293000344865 0 1 7 6 2 10 11 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_3 G r3_9) (r3_0 G r0_3))
                          · exact Or.inr (fast10 11026879973665 0 1 4 5 6 7 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_0 G b0_10))
                        · rcases e23 G with r2_7|b2_7
                          · rcases e50 G with r6_10|b6_10
                            · rcases e26 G with r2_10|b2_10
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 129743271232545 0 1 7 2 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_2 G r2_7) r2_6 r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 508226144545 0 1 4 6 7 8 9 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) (b9_3 G b3_9) (b3_2 G) b2_5 (b5_0 G b0_5))
                              · exact Or.inr (fast10 11026879973665 0 1 4 5 6 7 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 11027483944225 0 1 4 5 2 3 8 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 11649683752225 0 1 4 5 2 7 6 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                    · exact Or.inr (fast10 169350648789025 0 1 4 5 6 8 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 (b8_3 G b3_8) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
              · rcases e3 G with r0_5|b0_5
                · rcases e26 G with r2_10|b2_10
                  · rcases e7 G with r0_9|b0_9
                    · rcases e40 G with r4_10|b4_10
                      · exact Or.inl (fast9 78066140861985 0 1 7 11 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                      · rcases e37 G with r4_7|b4_7
                        · exact Or.inl (fast9 52778547823905 0 1 11 3 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                        · rcases e4 G with r0_6|b0_6
                          · rcases e24 G with r2_8|b2_8
                            · exact Or.inl (fast9 95211640342305 0 1 7 3 11 10 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) r2_8 (r8_9 G) (r9_0 G r0_9))
                            · rcases e28 G with r3_4|b3_4
                              · exact Or.inl (fast9 75867117614625 0 1 7 11 10 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 149053702682145 0 1 3 7 6 2 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) (r6_2 G r2_6) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_0 G r0_9))
                                · rcases e5 G with r0_7|b0_7
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 130331587921185 0 1 7 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                    · rcases e27 G with r2_11|b2_11
                                      · rcases e21 G with r2_5|b2_5
                                        · rcases e38 G with r4_8|b4_8
                                          · exact Or.inl (fast9 653647103265 0 1 7 3 2 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                                          · rcases e44 G with r5_8|b5_8
                                            · exact Or.inl (fast9 158910306600225 0 1 7 3 2 5 8 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 r5_8 (r8_9 G) r9_11 (r11_0 G r0_11))
                                            · rcases e39 G with r4_9|b4_9
                                              · exact Or.inl (fast9 158880242287905 0 1 7 3 2 5 4 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_5 (r5_4 G) r4_9 r9_11 (r11_0 G r0_11))
                                              · rcases e23 G with r2_7|b2_7
                                                · rcases e2 G with r0_4|b0_4
                                                  · exact Or.inl (fast9 94558814291745 0 1 7 3 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) (r4_0 G r0_4))
                                                  · exact Or.inr (fast10 436349842465 0 1 3 2 8 9 5 6 7 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) b5_6 (b6_7 G) (b7_4 G b4_7) (b4_0 G b0_4))
                                                · exact Or.inr (fast10 9458867909665 0 1 3 2 7 4 5 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_7 (b7_4 G b4_7) (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                        · exact Or.inr (fast10 132602825946145 0 1 3 2 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                                      · exact Or.inr (fast10 88006437778465 0 1 3 2 11 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_11 (b11_4 G b4_11) (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_0 G b0_8))
                                  · exact Or.inr (fast10 436634924065 0 1 3 2 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · exact Or.inr (fast10 76384288571425 0 1 4 11 10 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                    · exact Or.inr (fast10 76594423201825 0 1 4 11 10 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                  · rcases e5 G with r0_7|b0_7
                    · rcases e53 G with r7_9|b7_9
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 88404127137825 0 1 7 3 11 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                        · rcases e40 G with r4_10|b4_10
                          · exact Or.inl (fast9 113250781377105 0 2 3 7 1 11 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
                          · rcases e8 G with r0_10|b0_10
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 151115823854625 0 1 3 2 6 7 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_6 (r6_7 G) r7_9 r9_11 (r11_10 G) (r10_0 G r0_10))
                              · exact Or.inr (fast10 4769437066000 1 3 2 10 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_1 G b1_4))
                            · exact Or.inr (fast10 11026879973665 0 1 4 5 6 7 8 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_3 G b3_8) (b3_2 G) b2_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 169751409598720 2 3 8 6 7 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
                    · exact Or.inr (fast10 5534757647905 0 1 4 5 10 2 3 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_2 G b2_10) (b2_3 G) b3_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                · exact Or.inr (fast10 76310993109025 0 1 4 11 10 9 8 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
        · rcases e26 G with r2_10|b2_10
          · rcases e24 G with r2_8|b2_8
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 158699914037025 0 1 7 6 9 8 2 3 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_0 G r0_11))
              · rcases e27 G with r2_11|b2_11
                · rcases e34 G with r3_10|b3_10
                  · exact Or.inl (fast9 111566875805985 0 1 7 3 10 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · exact Or.inr (fast10 10477124165665 0 1 4 5 6 7 8 9 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_0 G b0_3))
                · exact Or.inr (fast10 148459927873825 0 1 4 5 6 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
            · rcases e50 G with r6_10|b6_10
              · rcases e41 G with r4_11|b4_11
                · rcases e13 G with r1_5|b1_5
                  · exact Or.inl (fast9 87962946922785 0 1 5 4 11 3 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) r3_7 (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                  · rcases e53 G with r7_9|b7_9
                    · rcases e16 G with r1_8|b1_8
                      · exact Or.inl (fast9 167414872434465 0 1 8 9 7 3 2 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_7 G r7_9) (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_0 G r0_11))
                      · rcases e32 G with r3_8|b3_8
                        · exact Or.inl (fast9 132375992355105 0 1 7 3 8 9 11 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_8 (r8_9 G) r9_11 (r11_10 G) (r10_2 G r2_10) (r2_0 G r0_2))
                        · rcases e25 G with r2_9|b2_9
                          · rcases e6 G with r0_8|b0_8
                            · exact Or.inl (fast9 130331587921185 0 1 7 3 2 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                            · rcases e27 G with r2_11|b2_11
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 141034653157665 0 1 7 9 8 5 4 11 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_2 G r2_11) (r2_0 G r0_2))
                                · rcases e38 G with r4_8|b4_8
                                  · exact Or.inl (fast9 158772861879585 0 1 7 3 2 9 8 4 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) (r3_2 G) r2_9 (r9_8 G) (r8_4 G r4_8) r4_11 (r11_0 G r0_11))
                                  · rcases e34 G with r3_10|b3_10
                                    · exact Or.inl (fast9 164377860794145 0 1 7 6 10 3 2 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_3 G r3_10) (r3_2 G) r2_9 r9_11 (r11_0 G r0_11))
                                    · exact Or.inr (fast10 10477124165665 0 1 4 5 6 7 8 9 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_3 G b3_10) (b3_0 G b0_3))
                              · exact Or.inr (fast10 148459927873825 0 1 4 5 6 8 10 11 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_8 b8_10 (b10_11 G) (b11_2 G b2_11) (b2_3 G) (b3_0 G b0_3))
                          · exact Or.inr (fast10 581519517985 0 1 4 5 6 7 8 9 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_2 G b2_9) (b2_3 G) (b3_0 G b0_3))
                    · exact Or.inr (fast10 517095008545 0 1 4 5 6 7 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
                · exact Or.inr (fast10 76381704923425 0 1 4 11 10 5 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
              · exact Or.inr (fast10 7112554162465 0 1 4 5 6 10 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 b6_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) (b3_0 G b0_3))
          · exact Or.inr (fast10 8827856726305 0 1 4 5 6 7 8 10 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 b8_10 (b10_2 G b2_10) (b2_3 G) (b3_0 G b0_3))
      · rcases e3 G with r0_5|b0_5
        · rcases e28 G with r3_4|b3_4
          · exact Or.inl (fast9 52777725752865 0 1 11 7 6 2 3 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_4 (r4_5 G) (r5_0 G r0_5))
          · rcases e26 G with r2_10|b2_10
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 78066140861985 0 1 7 11 3 2 10 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_4 G r4_10) (r4_5 G) (r5_0 G r0_5))
              · rcases e25 G with r2_9|b2_9
                · rcases e4 G with r0_6|b0_6
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 95147215832865 0 1 7 3 11 10 2 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_3 G r3_7) r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e37 G with r4_7|b4_7
                      · exact Or.inl (fast9 52778547823905 0 1 11 3 2 6 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_3 G r3_11) (r3_2 G) r2_6 (r6_7 G) (r7_4 G r4_7) (r4_5 G) (r5_0 G r0_5))
                      · exact Or.inr (fast10 149096658829345 0 1 4 7 6 5 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) (b6_5 G b5_6) b5_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_0 G b0_8))
                  · exact Or.inr (fast10 113630242865185 0 1 4 5 9 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                · exact Or.inr (fast10 167844725858560 2 3 4 5 6 7 8 10 11 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_2 G b2_9))
            · exact Or.inr (fast10 169906310160640 2 3 4 5 6 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
        · exact Or.inr (fast10 151141319114785 0 1 4 6 7 8 9 11 10 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) b7_8 (b8_9 G) b9_11 (b11_10 G) (b10_5 G b5_10) (b5_0 G b0_5))
    · rcases e1 G with r0_3|b0_3
      · rcases e11 G with r1_3|b1_3
        · rcases e7 G with r0_9|b0_9
          · rcases e34 G with r3_10|b3_10
            · rcases e49 G with r6_9|b6_9
              · exact Or.inl (fast9 92979465302625 0 2 3 10 11 1 7 6 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_10 (r10_11 G) (r11_1 G r1_11) r1_7 (r7_6 G) r6_9 (r9_0 G r0_9))
              · rcases e28 G with r3_4|b3_4
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 71022392266785 0 1 7 11 3 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) r3_4 (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 76519943135265 0 1 7 11 10 3 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) r3_4 r4_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e4 G with r0_6|b0_6
                      · rcases e24 G with r2_8|b2_8
                        · exact Or.inl (fast9 76519942678305 0 1 7 11 10 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 105555420263025 0 2 3 4 5 11 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_1 G r1_11) r1_7 (r7_6 G) (r6_0 G r0_6))
                          · rcases e5 G with r0_7|b0_7
                            · rcases e10 G with r1_2|b1_2
                              · rcases e57 G with r8_11|b8_11
                                · exact Or.inl (fast9 123798976226625 0 6 7 1 2 3 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_2 (r2_3 G) r3_11 (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                                · rcases e43 G with r5_7|b5_7
                                  · exact Or.inl (fast9 57176910876705 0 1 11 10 3 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_3 G r3_10) r3_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                                  · rcases e6 G with r0_8|b0_8
                                    · rcases e33 G with r3_9|b3_9
                                      · exact Or.inl (fast9 95147249397825 0 6 7 1 11 10 3 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_11 (r11_10 G) (r10_3 G r3_10) r3_9 (r9_8 G) (r8_0 G r0_8))
                                      · exact Or.inr (fast10 92610641731840 2 3 9 10 11 5 4 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_9 b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_2 G b2_8))
                                    · exact Or.inr (fast10 167651200663585 0 1 4 5 7 6 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_6 G) b6_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_0 G b0_8))
                              · exact Or.inr (fast10 148868995613200 1 2 6 7 8 9 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_1 G b1_4))
                            · exact Or.inr (fast10 5942779512865 0 1 4 5 10 9 8 2 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_0 G b0_7))
                      · rcases e47 G with r5_11|b5_11
                        · rcases e32 G with r3_8|b3_8
                          · exact Or.inl (fast9 71022390177825 0 1 7 11 5 4 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_5 G r5_11) (r5_4 G) (r4_3 G r3_4) r3_8 (r8_9 G) (r9_0 G r0_9))
                          · exact Or.inr (fast10 5940111968545 0 1 4 5 10 9 8 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_9 G b9_10) (b9_8 G) (b8_3 G b3_8) (b3_2 G) b2_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 95075984146465 0 1 4 5 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                · rcases e47 G with r5_11|b5_11
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 88614845755425 0 1 3 7 11 5 4 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_0 G r0_9))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 130396364746785 0 1 3 7 6 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                        · rcases e4 G with r0_6|b0_6
                          · exact Or.inl (fast9 130396045987905 0 6 7 1 3 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e18 G with r1_10|b1_10
                              · exact Or.inl (fast9 130396280861265 0 2 3 7 1 10 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_7 (r7_1 G r1_7) r1_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_0 G r0_9))
                              · exact Or.inr (fast10 3659486693665 0 1 10 8 9 5 4 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_6 (b6_0 G b0_6))
                            · exact Or.inr (fast10 113286641304865 0 1 4 3 2 11 10 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_3 G b3_4) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_7 G b7_8) (b7_6 G) (b6_0 G b0_6))
                      · exact Or.inr (fast10 130122917290240 2 3 4 5 9 10 11 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
                  · exact Or.inr (fast10 95075984154880 2 3 4 5 11 10 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
            · rcases e41 G with r4_11|b4_11
              · rcases e4 G with r0_6|b0_6
                · rcases e44 G with r5_8|b5_8
                  · exact Or.inl (fast9 88614846738465 0 1 3 7 11 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_7 r7_11 (r11_4 G r4_11) (r4_5 G) r5_8 (r8_9 G) (r9_0 G r0_9))
                  · rcases e21 G with r2_5|b2_5
                    · exact Or.inl (fast9 123147606438945 0 1 3 2 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e8 G with r0_10|b0_10
                      · rcases e10 G with r1_2|b1_2
                        · rcases e6 G with r0_8|b0_8
                          · rcases e49 G with r6_9|b6_9
                            · exact Or.inl (fast9 88551068812065 0 1 2 3 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                            · rcases e59 G with r9_11|b9_11
                              · exact Or.inl (fast9 123734551717185 0 6 7 1 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                              · exact Or.inr (fast10 74038670598400 2 3 10 11 9 8 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_9 G b9_11) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5))
                          · exact Or.inr (fast10 9457606293025 0 1 4 5 6 2 3 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_0 G b0_8))
                        · exact Or.inr (fast10 4769437069840 1 2 3 10 9 8 7 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_10 (b10_9 G b9_10) (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_5 G b5_6) (b5_4 G) (b4_1 G b1_4))
                      · exact Or.inr (fast10 11649935410465 0 1 4 5 2 6 7 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 8066120780065 0 1 4 5 9 8 10 3 2 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_3 G b3_10) (b3_2 G) b2_6 (b6_0 G b0_6))
              · exact Or.inr (fast10 74185265455360 2 3 10 11 4 5 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6))
          · rcases e57 G with r8_11|b8_11
            · rcases e29 G with r3_5|b3_5
              · rcases e41 G with r4_11|b4_11
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 123515541948705 0 1 7 6 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e51 G with r6_11|b6_11
                    · exact Or.inl (fast9 87961810405665 0 1 7 6 11 4 5 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) (r5_3 G r3_5) (r3_2 G) (r2_0 G r0_2))
                    · exact Or.inr (fast10 111778793193505 0 1 4 5 10 11 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
                · exact Or.inr (fast10 76594423201825 0 1 4 11 10 5 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_5 G b5_10) b5_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
              · exact Or.inr (fast10 728118810145 0 1 4 5 3 2 6 7 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) (b9_0 G b0_9))
            · exact Or.inr (fast10 151352051433505 0 1 4 5 6 7 8 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 b8_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
        · exact Or.inr (fast10 9304318550800 1 3 2 6 7 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 (b3_2 G) b2_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_1 G b1_4))
      · exact Or.inr (fast10 371384887585 0 1 4 5 9 8 7 6 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_7 G b7_8) (b7_6 G) (b6_2 G b2_6) (b2_3 G) (b3_0 G b0_3))
  · exact Or.inr (fast10 186398984568865 0 1 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))

theorem b910_350 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (b5_6 : G.blue 5 6) (b3_7 : G.blue 3 7) (r0_10 : G.red 0 10) (r2_8 : G.red 2 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e49 G with r6_9|b6_9
  · exact Or.inl (fast9 150922550313585 0 2 8 9 6 7 1 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) (r7_1 G r1_7) r1_11 (r11_10 G) (r10_0 G r0_10))
  · rcases e48 G with r6_8|b6_8
    · exact Or.inl (fast9 150655440287265 0 1 7 6 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
    · rcases e41 G with r4_11|b4_11
      · rcases e53 G with r7_9|b7_9
        · exact Or.inl (fast9 150930251085345 0 1 7 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e58 G with r9_10|b9_10
          · exact Or.inl (fast9 80844974741025 0 1 7 11 3 2 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) r9_10 (r10_0 G r0_10))
          · rcases e20 G with r2_4|b2_4
            · rcases e43 G with r5_7|b5_7
              · exact Or.inl (fast9 150633902863905 0 1 7 5 4 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e12 G with r1_4|b1_4
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 150635072934945 0 1 4 2 3 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 150654572262945 0 1 4 5 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e11 G with r1_3|b1_3
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 151066885174305 0 1 3 2 8 9 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_9 G) (r9_4 G r4_9) r4_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e3 G with r0_5|b0_5
                            · exact Or.inl (fast9 150634974368865 0 5 4 2 3 1 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_1 G r1_3) r1_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e10 G with r1_2|b1_2
                              · rcases e21 G with r2_5|b2_5
                                · rcases e50 G with r6_10|b6_10
                                  · exact Or.inl (fast9 115450738705185 0 1 2 5 4 11 7 6 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) r6_10 (r10_0 G r0_10))
                                  · rcases e4 G with r0_6|b0_6
                                    · exact Or.inl (fast9 123147606438945 0 1 3 2 5 4 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_5 (r5_4 G) r4_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                    · rcases e25 G with r2_9|b2_9
                                      · rcases e52 G with r7_8|b7_8
                                        · exact Or.inl (fast9 151004339254305 0 1 3 2 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e16 G with r1_8|b1_8
                                          · exact Or.inl (fast9 150920862565665 0 1 8 9 2 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e59 G with r9_11|b9_11
                                            · exact Or.inl (fast9 151139903538465 0 1 4 5 2 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                                            · exact Or.inr (fast10 130306181496865 0 1 8 7 6 10 11 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_7 G b7_8) (b7_6 G) b6_10 (b10_11 G) (b11_9 G b9_11) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                      · rcases e51 G with r6_11|b6_11
                                        · exact Or.inl (fast9 150634824467025 0 2 5 4 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) (r4_1 G r1_4) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                        · exact Or.inr (fast10 132668155306240 2 3 7 5 4 6 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_5 G b5_7) (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
                                · rcases e51 G with r6_11|b6_11
                                  · rcases e46 G with r5_10|b5_10
                                    · exact Or.inl (fast9 97857416136225 0 1 7 6 11 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                                    · rcases e17 G with r1_9|b1_9
                                      · exact Or.inl (fast9 150922583867985 0 2 8 9 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_1 G r1_9) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 97857407715105 0 1 7 6 11 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                                        · exact Or.inr (fast10 5722920804385 0 1 9 8 10 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_3 G b3_10) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 95138704072960 2 3 7 6 11 10 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_2 G b2_5))
                              · exact Or.inr (fast10 589864321825 0 1 2 3 7 6 4 9 8 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) (b8_5 G b5_8) (b5_0 G b0_5))
                        · rcases e9 G with r0_11|b0_11
                          · rcases e3 G with r0_5|b0_5
                            · rcases e22 G with r2_6|b2_6
                              · exact Or.inl (fast9 123146184713505 0 1 7 6 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 88613767571265 0 5 4 1 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 80265163003425 0 1 7 11 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_4 (r4_5 G) r5_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 9522034127905 0 1 3 2 6 4 5 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_6 (b6_4 G b4_6) (b4_5 G) b5_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                            · rcases e26 G with r2_10|b2_10
                              · rcases e47 G with r5_11|b5_11
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 97857414039585 0 1 7 6 11 5 4 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) r2_10 (r10_0 G r0_10))
                                  · exact Or.inr (fast10 113903700815905 0 1 3 7 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                · exact Or.inr (fast10 167569568837665 0 1 3 6 7 9 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                              · exact Or.inr (fast10 6004509586465 0 1 3 2 10 8 9 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
                          · exact Or.inr (fast10 186397359419425 0 1 3 6 4 5 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_6 (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 186334527627520 2 3 6 4 5 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_7 b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                · rcases e9 G with r0_11|b0_11
                  · rcases e7 G with r0_9|b0_9
                    · rcases e30 G with r3_6|b3_6
                      · exact Or.inl (fast9 150633965901345 0 1 7 6 3 2 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) (r3_2 G) r2_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 71022390150945 0 1 7 11 5 4 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_0 G r0_9))
                        · rcases e11 G with r1_3|b1_3
                          · exact Or.inl (fast9 150785295930465 0 9 8 2 3 1 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_1 G r1_3) r1_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                          · exact Or.inr (fast10 148804571111440 1 3 6 7 9 8 10 11 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_5 G b5_11) (b5_4 G) (b4_1 G b1_4))
                    · rcases e27 G with r2_11|b2_11
                      · rcases e34 G with r3_10|b3_10
                        · rcases e47 G with r5_11|b5_11
                          · exact Or.inl (fast9 80265159804705 0 1 7 11 5 4 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_5 G r5_11) (r5_4 G) (r4_2 G r2_4) (r2_3 G) r3_10 (r10_0 G r0_10))
                          · exact Or.inr (fast10 95277814054945 0 1 4 5 11 10 8 6 7 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) b7_9 (b9_0 G b0_9))
                        · exact Or.inr (fast10 9523641413665 0 1 4 5 6 7 3 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_8 G b8_10) (b8_9 G) (b9_0 G b0_9))
                      · exact Or.inr (fast10 151321634367265 0 1 4 5 7 3 2 11 10 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_9 G b9_10) (b9_0 G b0_9))
                  · exact Or.inr (fast10 186334560059425 0 1 4 5 6 7 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
            · rcases e13 G with r1_5|b1_5
              · rcases e51 G with r6_11|b6_11
                · rcases e39 G with r4_9|b4_9
                  · exact Or.inl (fast9 88477199108385 0 1 7 6 11 4 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) r4_9 (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                  · rcases e11 G with r1_3|b1_3
                    · rcases e44 G with r5_8|b5_8
                      · exact Or.inl (fast9 150654574605345 0 1 3 2 8 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_8 (r8_5 G r5_8) (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e59 G with r9_11|b9_11
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 88403315300385 0 1 5 4 11 9 8 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_3 G) (r3_0 G r0_3))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e16 G with r1_8|b1_8
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 106069673117985 0 1 5 7 6 11 9 8 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 r5_7 (r7_6 G) r6_11 (r11_9 G r9_11) (r9_8 G) (r8_2 G r2_8) (r2_0 G r0_2))
                                · rcases e17 G with r1_9|b1_9
                                  · exact Or.inl (fast9 150920862564945 0 2 8 9 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_8 (r8_9 G) (r9_1 G r1_9) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 233093769505 0 1 9 7 6 8 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_7 G b7_9) (b7_6 G) b6_8 (b8_5 G b5_8) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                              · exact Or.inr (fast10 426618956065 0 1 8 6 7 9 5 4 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) b7_9 (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4) (b2_3 G) (b3_0 G b0_3))
                            · exact Or.inr (fast10 3661870047265 0 1 10 8 9 4 5 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                        · exact Or.inr (fast10 130314485244160 2 3 7 6 8 10 11 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_11 G) (b11_9 G b9_11) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
                    · rcases e9 G with r0_11|b0_11
                      · rcases e6 G with r0_8|b0_8
                        · rcases e2 G with r0_4|b0_4
                          · exact Or.inl (fast9 70370447667825 0 2 3 11 6 7 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) (r4_0 G r0_4))
                          · rcases e26 G with r2_10|b2_10
                            · rcases e46 G with r5_10|b5_10
                              · exact Or.inl (fast9 96757903395105 0 1 7 6 11 4 5 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_5 G) r5_10 (r10_2 G r2_10) (r2_0 G r0_2))
                              · exact Or.inr (fast10 9304066895905 0 1 3 7 6 8 9 10 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) b6_8 (b8_9 G) b9_10 (b10_5 G b5_10) (b5_4 G) (b4_0 G b0_4))
                            · exact Or.inr (fast10 6004508603425 0 1 3 2 10 8 9 6 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_5 G b5_6) (b5_4 G) (b4_0 G b0_4))
                        · exact Or.inr (fast10 663696520225 0 1 3 2 4 5 6 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 (b6_7 G) b7_9 (b9_8 G) (b8_0 G b0_8))
                      · exact Or.inr (fast10 185851948905505 0 1 3 2 4 5 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_4 (b4_5 G) b5_6 b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                · exact Or.inr (fast10 95138703089920 2 3 7 6 11 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_2 G b2_4))
              · rcases e7 G with r0_9|b0_9
                · rcases e4 G with r0_6|b0_6
                  · exact Or.inl (fast9 88614604138305 0 6 7 1 11 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_9 G) (r9_0 G r0_9))
                  · exact Or.inr (fast10 590460773665 0 1 5 4 2 3 7 9 8 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_6 G b6_8) (b6_0 G b0_6))
                · exact Or.inr (fast10 727866172705 0 1 5 4 2 3 7 6 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_0 G b0_9))
      · rcases e21 G with r2_5|b2_5
        · rcases e1 G with r0_3|b0_3
          · rcases e25 G with r2_9|b2_9
            · rcases e40 G with r4_10|b4_10
              · exact Or.inl (fast9 80265162020385 0 1 7 11 3 2 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_5 (r5_4 G) r4_10 (r10_0 G r0_10))
              · rcases e37 G with r4_7|b4_7
                · exact Or.inl (fast9 150633903846945 0 1 7 4 5 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                · rcases e17 G with r1_9|b1_9
                  · exact Or.inl (fast9 150995749315425 0 3 2 8 9 1 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_8 (r8_9 G) (r9_1 G r1_9) r1_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e3 G with r0_5|b0_5
                    · rcases e26 G with r2_10|b2_10
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 70399624238625 0 1 7 11 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_8 (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                        · rcases e39 G with r4_9|b4_9
                          · exact Or.inl (fast9 70850595804705 0 1 7 11 3 2 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_4 G r4_9) (r4_5 G) (r5_0 G r0_5))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e30 G with r3_6|b3_6
                              · exact Or.inl (fast9 113250579535905 0 1 7 6 3 11 10 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_3 G r3_6) r3_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_0 G r0_5))
                              · rcases e11 G with r1_3|b1_3
                                · exact Or.inl (fast9 150634974368865 0 5 4 2 3 1 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_2 G r2_4) (r2_3 G) (r3_1 G r1_3) r1_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 132668122865680 1 3 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_3 b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                            · exact Or.inr (fast10 167569027375360 2 3 7 6 5 9 8 10 11 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_2 G b2_4))
                      · exact Or.inr (fast10 169759462662400 2 3 7 6 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
                    · exact Or.inr (fast10 111276322127905 0 1 9 8 10 11 4 7 6 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_7 (b7_6 G) (b6_5 G b5_6) (b5_0 G b0_5))
            · exact Or.inr (fast10 132668122865920 2 3 7 6 5 4 11 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_2 G b2_9))
          · rcases e17 G with r1_9|b1_9
            · rcases e12 G with r1_4|b1_4
              · rcases e26 G with r2_10|b2_10
                · rcases e30 G with r3_6|b3_6
                  · exact Or.inl (fast9 111053227848720 1 4 5 2 10 11 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_11 G) (r11_3 G r3_11) r3_6 (r6_7 G) (r7_1 G r1_7))
                  · rcases e13 G with r1_5|b1_5
                    · rcases e39 G with r4_9|b4_9
                      · exact Or.inl (fast9 150929445975585 0 1 4 9 8 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) (r8_2 G r2_8) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 164929013482785 0 1 4 5 2 10 6 7 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_0 G r0_11))
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 123147605206305 0 1 4 5 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                            · rcases e25 G with r2_9|b2_9
                              · rcases e38 G with r4_8|b4_8
                                · exact Or.inl (fast9 150993870485025 0 1 4 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                · rcases e16 G with r1_8|b1_8
                                  · rcases e37 G with r4_7|b4_7
                                    · exact Or.inl (fast9 115450066532385 0 1 5 4 7 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                                    · rcases e3 G with r0_5|b0_5
                                      · exact Or.inl (fast9 150993872385585 0 5 1 8 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_1 G r1_5) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                      · exact Or.inr (fast10 148804320436225 0 3 7 6 9 8 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 113540010975265 0 1 8 9 4 11 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_4 G b4_9) b4_11 (b11_10 G) (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                              · exact Or.inr (fast10 130038902563585 0 3 2 9 8 10 11 4 5 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) (b4_5 G) b5_6 (b6_0 G b0_6))
                        · exact Or.inr (fast10 186333740212225 0 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_0 G b0_11))
                    · exact Or.inr (fast10 94590618345505 0 1 5 4 11 10 8 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                · exact Or.inr (fast10 169759462662400 2 3 7 6 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_2 G b2_10))
              · exact Or.inr (fast10 76375658831905 0 1 4 11 10 8 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
            · exact Or.inr (fast10 111276563341345 0 1 9 8 10 11 4 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) b8_10 (b10_11 G) (b11_4 G b4_11) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
        · exact Or.inr (fast10 113903415927040 2 3 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))

theorem b910_351 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (b5_6 : G.blue 5 6) (b3_7 : G.blue 3 7) (r0_10 : G.red 0 10) (b2_8 : G.blue 2 8) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e59 G with r9_11|b9_11
  · rcases e41 G with r4_11|b4_11
    · rcases e48 G with r6_8|b6_8
      · exact Or.inl (fast9 123579966458145 0 1 7 6 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
      · rcases e12 G with r1_4|b1_4
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 123579098433825 0 1 4 5 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 150634502763105 0 2 3 6 7 1 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_4 r4_11 (r11_10 G) (r10_0 G r0_10))
            · rcases e29 G with r3_5|b3_5
              · exact Or.inl (fast9 150634976588385 0 2 3 5 4 1 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_5 (r5_4 G) (r4_1 G r1_4) r1_7 r7_11 (r11_10 G) (r10_0 G r0_10))
              · rcases e17 G with r1_9|b1_9
                · rcases e32 G with r3_8|b3_8
                  · exact Or.inl (fast9 150993870729825 0 2 3 8 9 1 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_4 r4_11 (r11_10 G) (r10_0 G r0_10))
                  · rcases e38 G with r4_8|b4_8
                    · rcases e22 G with r2_6|b2_6
                      · exact Or.inl (fast9 105915906984225 0 1 4 8 9 11 7 6 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) r9_11 (r11_7 G r7_11) (r7_6 G) (r6_2 G r2_6) (r2_0 G r0_2))
                      · rcases e21 G with r2_5|b2_5
                        · exact Or.inl (fast9 70738925521185 0 1 7 11 9 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_9 G r9_11) (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e43 G with r5_7|b5_7
                            · exact Or.inl (fast9 151140708974625 0 1 7 5 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                            · rcases e11 G with r1_3|b1_3
                              · exact Or.inl (fast9 151139899486785 0 2 3 1 4 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 r4_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e9 G with r0_11|b0_11
                                · rcases e7 G with r0_9|b0_9
                                  · exact Or.inl (fast9 150783417153105 0 9 8 4 1 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_4 G r4_8) (r4_1 G r1_4) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 727014848545 0 1 3 7 6 4 5 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) b2_8 (b8_9 G) (b9_0 G b0_9))
                                · exact Or.inr (fast10 185851947922465 0 1 3 2 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_5 (b5_4 G) b4_6 b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e51 G with r6_11|b6_11
                              · rcases e7 G with r0_9|b0_9
                                · exact Or.inl (fast9 150785145176145 0 9 8 4 1 7 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_9 (r9_8 G) (r8_4 G r4_8) (r4_1 G r1_4) r1_7 (r7_6 G) r6_11 (r11_10 G) (r10_0 G r0_10))
                                · exact Or.inr (fast10 727301178145 0 1 2 3 7 6 4 5 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) (b9_0 G b0_9))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 70811135783505 0 2 3 11 1 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_1 G r1_11) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                                · exact Or.inr (fast10 113902627078945 0 1 2 3 6 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                            · exact Or.inr (fast10 185851947926305 0 1 2 3 5 4 6 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                    · rcases e14 G with r1_6|b1_6
                      · rcases e5 G with r0_7|b0_7
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 150635076125265 0 2 5 4 1 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_5 (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                          · rcases e10 G with r1_2|b1_2
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 123146432055585 0 1 6 7 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) (r7_5 G r5_7) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 123580218116385 0 1 6 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · rcases e58 G with r9_10|b9_10
                                  · exact Or.inl (fast9 76281169326705 0 2 3 11 10 9 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_9 G r9_10) (r9_1 G r1_9) r1_6 (r6_7 G) (r7_0 G r0_7))
                                  · rcases e27 G with r2_11|b2_11
                                    · rcases e47 G with r5_11|b5_11
                                      · exact Or.inl (fast9 70371299963505 0 2 3 11 5 4 1 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_5 G r5_11) (r5_4 G) (r4_1 G r1_4) r1_6 (r6_7 G) (r7_0 G r0_7))
                                      · exact Or.inr (fast10 132603699339520 2 3 7 6 4 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                                    · exact Or.inr (fast10 186398983594240 2 3 5 4 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                            · rcases e3 G with r0_5|b0_5
                              · exact Or.inl (fast9 70370196992625 0 2 3 11 7 6 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6) r1_4 (r4_5 G) (r5_0 G r0_5))
                              · exact Or.inr (fast10 654288831265 0 1 2 3 7 6 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                        · rcases e26 G with r2_10|b2_10
                          · rcases e52 G with r7_8|b7_8
                            · exact Or.inl (fast9 123580218116385 0 1 6 7 8 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                            · rcases e13 G with r1_5|b1_5
                              · rcases e28 G with r3_4|b3_4
                                · exact Or.inl (fast9 97857659369505 0 1 6 7 11 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_0 G r0_10))
                                · rcases e10 G with r1_2|b1_2
                                  · rcases e58 G with r9_10|b9_10
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 78653736310305 0 1 4 11 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_0 G r0_8))
                                      · rcases e33 G with r3_9|b3_9
                                        · exact Or.inl (fast9 98268855171105 0 1 5 4 11 9 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_5 (r5_4 G) r4_11 (r11_9 G r9_11) (r9_3 G r3_9) (r3_2 G) r2_10 (r10_0 G r0_10))
                                        · rcases e46 G with r5_10|b5_10
                                          · exact Or.inl (fast9 129055181736225 0 1 4 5 10 9 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_9 G r9_10) r9_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                          · rcases e27 G with r2_11|b2_11
                                            · rcases e18 G with r1_10|b1_10
                                              · rcases e9 G with r0_11|b0_11
                                                · rcases e43 G with r5_7|b5_7
                                                  · exact Or.inl (fast9 115450067515425 0 1 4 5 7 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                                                  · rcases e16 G with r1_8|b1_8
                                                    · exact Or.inl (fast9 78653738407440 1 5 4 11 3 2 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_9 G r9_10) (r9_8 G) (r8_1 G r1_8))
                                                    · exact Or.inr (fast10 428044997665 0 1 8 2 3 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                                · exact Or.inr (fast10 185843830965505 0 7 6 3 2 8 4 5 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) b5_10 (b10_11 G) (b11_0 G b0_11))
                                              · exact Or.inr (fast10 3335734519585 0 1 10 5 4 3 2 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_5 G b5_10) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                                            · exact Or.inr (fast10 113293243532545 0 7 6 3 2 11 10 5 4 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_5 G b5_10) (b5_4 G) b4_8 (b8_0 G b0_8))
                                    · rcases e27 G with r2_11|b2_11
                                      · rcases e51 G with r6_11|b6_11
                                        · rcases e43 G with r5_7|b5_7
                                          · exact Or.inl (fast9 133042354194465 0 1 4 5 7 6 11 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_2 G r2_11) r2_10 (r10_0 G r0_10))
                                          · rcases e9 G with r0_11|b0_11
                                            · rcases e47 G with r5_11|b5_11
                                              · rcases e37 G with r4_7|b4_7
                                                · exact Or.inl (fast9 115449878771745 0 1 4 7 6 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                                                · rcases e6 G with r0_8|b0_8
                                                  · exact Or.inl (fast9 70957161329265 0 2 3 11 4 5 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_1 G r1_5) r1_9 (r9_8 G) (r8_0 G r0_8))
                                                  · rcases e57 G with r8_11|b8_11
                                                    · rcases e33 G with r3_9|b3_9
                                                      · exact Or.inl (fast9 88467740789025 0 1 4 5 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                                                      · rcases e18 G with r1_10|b1_10
                                                        · rcases e39 G with r4_9|b4_9
                                                          · exact Or.inl (fast9 115745073887265 0 1 4 9 8 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                                                          · rcases e11 G with r1_3|b1_3
                                                            · rcases e53 G with r7_9|b7_9
                                                              · exact Or.inl (fast9 133411398223905 0 1 6 7 9 8 11 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_9 (r9_8 G) r8_11 (r11_2 G r2_11) r2_10 (r10_0 G r0_10))
                                                              · rcases e16 G with r1_8|b1_8
                                                                · rcases e49 G with r6_9|b6_9
                                                                  · exact Or.inl (fast9 115745124022305 0 1 6 9 8 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 r6_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                                                                  · rcases e4 G with r0_6|b0_6
                                                                    · exact Or.inl (fast9 123147607421505 0 2 3 1 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                                                    · rcases e40 G with r4_10|b4_10
                                                                      · exact Or.inl (fast9 96758154070305 0 1 6 7 11 5 4 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_5 G r5_11) (r5_4 G) r4_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                                                      · rcases e3 G with r0_5|b0_5
                                                                        · exact Or.inl (fast9 123147006784065 0 2 3 1 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) (r3_1 G r1_3) r1_6 (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                                                        · exact Or.inr (fast10 4770251376385 0 5 4 10 9 8 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_10 (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                                                · exact Or.inr (fast10 428045980705 0 1 8 2 3 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_2 G b2_8) (b2_3 G) b3_9 (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                                            · exact Or.inr (fast10 436635907105 0 1 3 2 8 9 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                                        · exact Or.inr (fast10 3318558975265 0 1 10 8 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_8 G b8_10) (b8_2 G b2_8) (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) (b7_0 G b0_7))
                                                    · exact Or.inr (fast10 167650884133120 2 3 6 7 4 5 9 10 11 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_8 G b8_11) (b8_2 G b2_8))
                                              · exact Or.inr (fast10 132604236079360 2 3 4 6 7 5 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
                                            · exact Or.inr (fast10 186397825979905 0 7 5 4 3 2 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_5 G b5_7) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) b9_10 (b10_11 G) (b11_0 G b0_11))
                                        · exact Or.inr (fast10 130131473670400 2 3 4 5 9 10 11 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_9 b9_10 (b10_11 G) (b11_6 G b6_11) (b6_7 G) b7_8 (b8_2 G b2_8))
                                      · exact Or.inr (fast10 186398984577280 2 3 4 5 6 7 8 9 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_4 (b4_5 G) b5_6 (b6_7 G) b7_8 (b8_9 G) b9_10 (b10_11 G) (b11_2 G b2_11))
                                  · exact Or.inr (fast10 518238061345 0 1 2 3 4 5 9 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                              · rcases e39 G with r4_9|b4_9
                                · rcases e25 G with r2_9|b2_9
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 115450067515425 0 1 4 5 7 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                                    · rcases e49 G with r6_9|b6_9
                                      · exact Or.inl (fast9 123421874948385 0 1 4 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                      · exact Or.inr (fast10 445153318945 0 1 5 4 6 9 8 2 3 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_0 G b0_7))
                                  · exact Or.inr (fast10 445220668705 0 1 5 3 2 9 8 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) b4_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 509645178145 0 1 5 3 2 8 9 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_3 G b3_5) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) b4_6 (b6_7 G) (b7_0 G b0_7))
                          · rcases e18 G with r1_10|b1_10
                            · rcases e9 G with r0_11|b0_11
                              · rcases e11 G with r1_3|b1_3
                                · rcases e16 G with r1_8|b1_8
                                  · rcases e13 G with r1_5|b1_5
                                    · rcases e22 G with r2_6|b2_6
                                      · exact Or.inl (fast9 150634223829585 0 2 6 7 1 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 r2_6 (r6_7 G) (r7_1 G r1_7) r1_5 (r5_4 G) r4_11 (r11_10 G) (r10_0 G r0_10))
                                      · rcases e2 G with r0_4|b0_4
                                        · exact Or.inl (fast9 70370196009585 0 2 3 11 7 6 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6) r1_5 (r5_4 G) (r4_0 G r0_4))
                                        · exact Or.inr (fast10 6896261170945 0 4 5 9 8 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                    · exact Or.inr (fast10 6621383395105 0 1 5 4 8 10 2 3 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 (b5_4 G) b4_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_6 (b6_7 G) (b7_0 G b0_7))
                                  · exact Or.inr (fast10 4413774652705 0 1 8 10 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 b8_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                                · exact Or.inr (fast10 436634924065 0 1 3 2 8 9 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                              · exact Or.inr (fast10 185852417566465 0 7 6 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                            · exact Or.inr (fast10 3335736742945 0 1 10 2 3 5 4 8 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_10 (b10_2 G b2_10) (b2_3 G) b3_5 (b5_4 G) b4_8 (b8_6 G b6_8) (b6_7 G) (b7_0 G b0_7))
                      · rcases e9 G with r0_11|b0_11
                        · rcases e3 G with r0_5|b0_5
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 123146184713505 0 1 7 6 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                            · rcases e52 G with r7_8|b7_8
                              · exact Or.inl (fast9 151141243617345 0 5 4 1 7 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_7 r7_8 (r8_9 G) r9_11 (r11_10 G) (r10_0 G r0_10))
                              · rcases e51 G with r6_11|b6_11
                                · exact Or.inl (fast9 70370448650865 0 2 3 11 6 7 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7) r1_4 (r4_5 G) (r5_0 G r0_5))
                                · rcases e25 G with r2_9|b2_9
                                  · exact Or.inl (fast9 150976692713025 0 5 4 1 9 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_9 (r9_2 G r2_9) (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 95276141912320 2 3 7 6 11 10 8 4 5 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) b5_9 (b9_2 G b2_9))
                          · rcases e27 G with r2_11|b2_11
                            · rcases e25 G with r2_9|b2_9
                              · rcases e51 G with r6_11|b6_11
                                · rcases e26 G with r2_10|b2_10
                                  · rcases e43 G with r5_7|b5_7
                                    · exact Or.inl (fast9 133042354194465 0 1 4 5 7 6 11 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 (r7_6 G) r6_11 (r11_2 G r2_11) r2_10 (r10_0 G r0_10))
                                    · rcases e52 G with r7_8|b7_8
                                      · exact Or.inl (fast9 70950259460385 0 1 4 11 6 7 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_11 (r11_6 G r6_11) (r6_7 G) r7_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                      · rcases e47 G with r5_11|b5_11
                                        · rcases e28 G with r3_4|b3_4
                                          · exact Or.inl (fast9 97857407711265 0 1 7 6 11 4 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_11 (r11_4 G r4_11) (r4_3 G r3_4) (r3_2 G) r2_10 (r10_0 G r0_10))
                                          · rcases e7 G with r0_9|b0_9
                                            · rcases e37 G with r4_7|b4_7
                                              · exact Or.inl (fast9 106172749412385 0 1 4 7 6 11 3 2 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_7 (r7_6 G) r6_11 (r11_3 G r3_11) (r3_2 G) r2_9 (r9_0 G r0_9))
                                              · exact Or.inr (fast10 653969942305 0 1 6 7 4 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_4 G b4_7) (b4_3 G b3_4) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                            · exact Or.inr (fast10 727515953185 0 1 6 4 5 7 3 2 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) b5_7 (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_0 G b0_9))
                                        · exact Or.inr (fast10 167156966774305 0 1 6 7 3 2 8 10 11 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_5 G b5_11) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 7732076303905 0 1 6 7 3 2 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                                · rcases e34 G with r3_10|b3_10
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e43 G with r5_7|b5_7
                                      · exact Or.inl (fast9 115450067519265 0 1 4 5 7 11 2 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_2 G r2_11) (r2_3 G) r3_10 (r10_0 G r0_10))
                                      · rcases e52 G with r7_8|b7_8
                                        · exact Or.inl (fast9 151004339438625 0 1 4 2 9 8 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_9 (r9_8 G) (r8_7 G r7_8) r7_11 (r11_10 G) (r10_0 G r0_10))
                                        · rcases e49 G with r6_9|b6_9
                                          · exact Or.inl (fast9 150978670298145 0 1 4 2 9 6 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) r2_9 (r9_6 G r6_9) (r6_7 G) r7_11 (r11_10 G) (r10_0 G r0_10))
                                          · rcases e39 G with r4_9|b4_9
                                            · rcases e46 G with r5_10|b5_10
                                              · exact Or.inl (fast9 164376992769825 0 1 4 5 10 3 2 9 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_3 G r3_10) (r3_2 G) r2_9 r9_11 (r11_0 G r0_11))
                                              · rcases e6 G with r0_8|b0_8
                                                · exact Or.inl (fast9 130330782815265 0 1 4 2 3 10 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_2 G r2_4) (r2_3 G) r3_10 (r10_11 G) (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                                · rcases e10 G with r1_2|b1_2
                                                  · rcases e37 G with r4_7|b4_7
                                                    · exact Or.inl (fast9 167470170404385 0 1 7 4 9 2 3 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) r4_9 (r9_2 G r2_9) (r2_3 G) r3_10 (r10_11 G) (r11_0 G r0_11))
                                                    · exact Or.inr (fast10 298561664545 0 1 6 9 8 2 3 7 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_4 G b4_7) (b4_5 G) (b5_0 G b0_5))
                                                  · exact Or.inr (fast10 150676165772065 0 1 2 3 5 4 6 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 b6_11 (b11_10 G) (b10_8 G b8_10) (b8_0 G b0_8))
                                            · exact Or.inr (fast10 580955756065 0 1 6 7 3 2 8 9 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_4 G b4_9) (b4_5 G) (b5_0 G b0_5))
                                    · exact Or.inr (fast10 653970069025 0 1 6 7 3 2 4 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 b4_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
                                  · exact Or.inr (fast10 75900723488545 0 1 6 11 10 3 2 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 b6_11 (b11_10 G) (b10_3 G b3_10) (b3_2 G) b2_8 (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                              · exact Or.inr (fast10 516531246625 0 1 6 7 3 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                            · exact Or.inr (fast10 113284118824225 0 1 6 3 2 11 10 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_3 G b3_6) (b3_2 G) b2_11 (b11_10 G) (b10_8 G b8_10) (b8_4 G b4_8) (b4_5 G) (b5_0 G b0_5))
                        · exact Or.inr (fast10 185851880695585 0 1 6 4 5 3 2 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_3 G b3_5) (b3_2 G) b2_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                · rcases e3 G with r0_5|b0_5
                  · rcases e10 G with r1_2|b1_2
                    · rcases e5 G with r0_7|b0_7
                      · rcases e22 G with r2_6|b2_6
                        · exact Or.inl (fast9 123146184713505 0 1 7 6 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 129743539667505 0 2 1 7 6 10 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_1 G r1_2) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                          · rcases e9 G with r0_11|b0_11
                            · rcases e32 G with r3_8|b3_8
                              · exact Or.inl (fast9 123579103986465 0 1 2 3 8 9 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_8 (r8_9 G) r9_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                              · rcases e4 G with r0_6|b0_6
                                · exact Or.inl (fast9 123147603109185 0 5 4 1 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 150634169071185 0 5 4 7 1 2 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_7 (r7_1 G r1_7) r1_2 (r2_3 G) r3_11 (r11_10 G) (r10_0 G r0_10))
                                  · exact Or.inr (fast10 225929880865 0 1 9 8 2 3 5 4 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_7 (b7_6 G) (b6_0 G b0_6))
                            · exact Or.inr (fast10 186040944977185 0 1 9 8 2 3 5 6 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 b5_6 b6_10 (b10_11 G) (b11_0 G b0_11))
                      · exact Or.inr (fast10 226181539105 0 1 9 8 2 3 5 4 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) (b7_0 G b0_7))
                    · rcases e54 G with r7_10|b7_10
                      · exact Or.inl (fast9 75867922903665 0 2 3 11 10 7 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_7 G r7_10) (r7_1 G r1_7) r1_4 (r4_5 G) (r5_0 G r0_5))
                      · exact Or.inr (fast10 9523926741520 1 2 3 5 4 6 7 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_5 (b5_4 G) b4_6 (b6_7 G) b7_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                  · exact Or.inr (fast10 225362666785 0 1 9 8 2 3 7 6 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) (b5_0 G b0_5))
        · rcases e3 G with r0_5|b0_5
          · rcases e30 G with r3_6|b3_6
            · exact Or.inl (fast9 123146721571425 0 2 3 6 7 1 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_6 (r6_7 G) (r7_1 G r1_7) r1_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
            · rcases e26 G with r2_10|b2_10
              · rcases e49 G with r6_9|b6_9
                · exact Or.inl (fast9 115793190746145 0 1 7 6 9 11 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 r9_11 (r11_3 G r3_11) (r3_2 G) r2_10 (r10_0 G r0_10))
                · rcases e6 G with r0_8|b0_8
                  · rcases e22 G with r2_6|b2_6
                    · exact Or.inl (fast9 123146184713505 0 1 7 6 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                    · rcases e1 G with r0_3|b0_3
                      · rcases e50 G with r6_10|b6_10
                        · exact Or.inl (fast9 127545053291265 0 3 2 10 6 7 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_3 (r3_2 G) r2_10 (r10_6 G r6_10) (r6_7 G) r7_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                        · rcases e10 G with r1_2|b1_2
                          · rcases e4 G with r0_6|b0_6
                            · exact Or.inl (fast9 70371044972145 0 5 4 11 3 2 1 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_1 G r1_2) r1_7 (r7_6 G) (r6_0 G r0_6))
                            · exact Or.inr (fast10 371955304225 0 1 4 5 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                          · exact Or.inr (fast10 7178058084880 1 2 3 7 6 10 8 9 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_2 (b2_3 G) b3_7 (b7_6 G) b6_10 (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_4 G) (b4_1 G b1_4))
                      · exact Or.inr (fast10 371921757985 0 1 4 5 9 8 2 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) b2_6 (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                  · exact Or.inr (fast10 388531194145 0 1 4 5 9 6 7 3 2 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_0 G b0_8))
              · rcases e4 G with r0_6|b0_6
                · rcases e17 G with r1_9|b1_9
                  · rcases e32 G with r3_8|b3_8
                    · exact Or.inl (fast9 150995749319265 0 2 3 8 9 1 7 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_8 (r8_9 G) (r9_1 G r1_9) r1_7 r7_11 (r11_10 G) (r10_0 G r0_10))
                    · rcases e6 G with r0_8|b0_8
                      · rcases e38 G with r4_8|b4_8
                        · exact Or.inl (fast9 70811135783505 0 2 3 11 1 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_1 G r1_11) r1_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_0 G r0_5))
                        · rcases e18 G with r1_10|b1_10
                          · rcases e22 G with r2_6|b2_6
                            · exact Or.inl (fast9 123146184713505 0 1 7 6 2 3 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) (r6_2 G r2_6) (r2_3 G) r3_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                            · rcases e9 G with r0_11|b0_11
                              · rcases e44 G with r5_8|b5_8
                                · exact Or.inl (fast9 123368646281505 0 1 9 8 5 4 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_9 (r9_8 G) (r8_5 G r5_8) (r5_4 G) r4_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                                · rcases e51 G with r6_11|b6_11
                                  · exact Or.inl (fast9 70958849208945 0 2 3 11 6 7 1 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_6 G r6_11) (r6_7 G) (r7_1 G r1_7) r1_9 (r9_8 G) (r8_0 G r0_8))
                                  · rcases e53 G with r7_9|b7_9
                                    · exact Or.inl (fast9 76456591897185 0 2 3 11 10 1 7 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_1 G r1_10) r1_7 r7_9 (r9_8 G) (r8_0 G r0_8))
                                    · exact Or.inr (fast10 169622090686720 2 3 7 9 8 4 5 6 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 b7_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 b6_11 (b11_10 G) (b10_2 G b2_10))
                              · exact Or.inr (fast10 185851913139745 0 1 4 5 6 2 3 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_2 G b2_6) (b2_3 G) b3_8 b8_10 (b10_11 G) (b11_0 G b0_11))
                          · exact Or.inr (fast10 11293452044560 1 4 5 9 8 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_1 G b1_10))
                      · exact Or.inr (fast10 9940253243425 0 1 4 5 6 7 3 2 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_0 G b0_8))
                  · exact Or.inr (fast10 9523355084560 1 4 5 6 7 3 2 10 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_8 G b8_10) (b8_9 G) (b9_1 G b1_9))
                · exact Or.inr (fast10 371955304225 0 1 4 5 9 8 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_2 G b2_8) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
          · exact Or.inr (fast10 654255023905 0 1 4 6 7 3 2 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_0 G b0_5))
    · rcases e49 G with r6_9|b6_9
      · rcases e32 G with r3_8|b3_8
        · exact Or.inl (fast9 151003332636705 0 1 7 6 9 8 3 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) r3_11 (r11_10 G) (r10_0 G r0_10))
        · rcases e10 G with r1_2|b1_2
          · rcases e58 G with r9_10|b9_10
            · exact Or.inl (fast9 98408018756385 0 1 2 3 11 7 6 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 r9_10 (r10_0 G r0_10))
            · exact Or.inr (fast10 132603698356480 2 3 7 6 5 4 11 10 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_5 G b5_6) (b5_4 G) b4_11 (b11_10 G) (b10_9 G b9_10) (b9_8 G) (b8_2 G b2_8))
          · rcases e6 G with r0_8|b0_8
            · exact Or.inl (fast9 70958882763345 0 2 3 11 1 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_1 G r1_11) r1_7 (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
            · exact Or.inr (fast10 662876668705 0 1 2 3 7 6 4 5 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) (b8_0 G b0_8))
      · exact Or.inr (fast10 151020519235840 2 3 7 6 9 5 4 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))
  · exact Or.inr (fast10 151157958058240 2 3 7 6 4 5 9 11 10 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 b9_11 (b11_10 G) (b10_8 G b8_10) (b8_2 G b2_8))

theorem b910_352 (r0_2 : G.red 0 2) (b4_6 : G.blue 4 6) (b8_10 : G.blue 8 10) (b5_9 : G.blue 5 9) (r7_11 : G.red 7 11) (r1_7 : G.red 1 7) (r3_11 : G.red 3 11) (r1_11 : G.red 1 11) (b5_6 : G.blue 5 6) (b3_7 : G.blue 3 7) (b0_10 : G.blue 0 10) : Has 12 9 G.red ∨ Has 12 10 G.blue := by
  rcases e25 G with r2_9|b2_9
  · rcases e11 G with r1_3|b1_3
    · rcases e48 G with r6_8|b6_8
      · exact Or.inl (fast9 70950007617825 0 1 3 11 7 6 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_7 G r7_11) (r7_6 G) r6_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
      · rcases e12 G with r1_4|b1_4
        · rcases e44 G with r5_8|b5_8
          · exact Or.inl (fast9 141100684834320 1 4 5 8 9 2 3 11 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) r5_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_1 G r1_7))
          · rcases e26 G with r2_10|b2_10
            · rcases e38 G with r4_8|b4_8
              · rcases e43 G with r5_7|b5_7
                · exact Or.inl (fast9 53357458098465 0 1 11 7 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                · rcases e47 G with r5_11|b5_11
                  · exact Or.inl (fast9 70948570413345 0 1 3 11 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_5 G r5_11) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                  · rcases e10 G with r1_2|b1_2
                    · rcases e46 G with r5_10|b5_10
                      · exact Or.inl (fast9 57754430867745 0 1 11 10 5 4 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) r4_8 (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 70885583696400 1 2 3 11 7 6 9 8 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_4 G r4_8) (r4_1 G r1_4))
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 148794847237665 0 1 4 8 9 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 r4_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                          · rcases e13 G with r1_5|b1_5
                            · exact Or.inl (fast9 57616996246800 1 3 11 10 2 9 8 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_11 (r11_10 G) (r10_2 G r2_10) r2_9 (r9_8 G) (r8_4 G r4_8) (r4_5 G) (r5_1 G r1_5))
                            · exact Or.inr (fast10 76375661781025 0 1 5 11 10 8 9 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                    · exact Or.inr (fast10 11035222688545 0 1 2 3 7 6 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_0 G b0_10))
              · rcases e10 G with r1_2|b1_2
                · rcases e49 G with r6_9|b6_9
                  · rcases e6 G with r0_8|b0_8
                    · exact Or.inl (fast9 88551068812065 0 1 2 3 11 7 6 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_0 G r0_8))
                    · rcases e32 G with r3_8|b3_8
                      · exact Or.inl (fast9 53220097427745 0 1 11 7 6 9 8 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_8 G) (r8_3 G r3_8) (r3_2 G) (r2_0 G r0_2))
                      · rcases e47 G with r5_11|b5_11
                        · exact Or.inl (fast9 88512418482465 0 1 4 5 11 7 6 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) r6_9 (r9_2 G r2_9) (r2_0 G r0_2))
                        · rcases e16 G with r1_8|b1_8
                          · exact Or.inl (fast9 123434759653665 0 1 8 9 6 7 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_6 G r6_9) (r6_7 G) r7_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                          · exact Or.inr (fast10 169339127283745 0 1 8 3 7 6 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_3 G b3_8) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                  · rcases e27 G with r2_11|b2_11
                    · rcases e4 G with r0_6|b0_6
                      · rcases e46 G with r5_10|b5_10
                        · exact Or.inl (fast9 128645163320865 0 1 4 5 10 2 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_2 G r2_10) r2_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                        · rcases e52 G with r7_8|b7_8
                          · exact Or.inl (fast9 70813424301345 0 1 3 11 2 9 8 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_9 (r9_8 G) (r8_7 G r7_8) (r7_6 G) (r6_0 G r0_6))
                          · rcases e20 G with r2_4|b2_4
                            · rcases e43 G with r5_7|b5_7
                              · exact Or.inl (fast9 70371050403105 0 1 3 11 2 4 5 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_2 G r2_11) r2_4 (r4_5 G) r5_7 (r7_6 G) (r6_0 G r0_6))
                              · rcases e3 G with r0_5|b0_5
                                · exact Or.inl (fast9 123147603109185 0 5 4 1 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_5 (r5_4 G) (r4_1 G r1_4) r1_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e6 G with r0_8|b0_8
                                    · exact Or.inl (fast9 123734551717185 0 6 7 1 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_6 (r6_7 G) (r7_1 G r1_7) r1_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                    · rcases e21 G with r2_5|b2_5
                                      · exact Or.inl (fast9 123147605206305 0 1 4 5 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                      · rcases e16 G with r1_8|b1_8
                                        · exact Or.inl (fast9 123435363624225 0 1 8 9 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                        · exact Or.inr (fast10 11284583053345 0 1 8 9 6 7 3 2 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_9 G) (b9_6 G b6_9) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 b5_10 (b10_0 G b0_10))
                                  · rcases e21 G with r2_5|b2_5
                                    · exact Or.inl (fast9 123147605206305 0 1 4 5 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                                    · exact Or.inr (fast10 169906056217345 0 5 2 3 7 6 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                            · rcases e16 G with r1_8|b1_8
                              · exact Or.inl (fast9 123435363624225 0 1 8 9 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                              · exact Or.inr (fast10 11009420453665 0 1 8 6 7 3 2 4 5 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_4 (b4_5 G) b5_10 (b10_0 G b0_10))
                      · rcases e21 G with r2_5|b2_5
                        · rcases e30 G with r3_6|b3_6
                          · exact Or.inl (fast9 94559133050640 1 3 6 7 11 10 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_6 (r6_7 G) r7_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) (r4_1 G r1_4))
                          · rcases e50 G with r6_10|b6_10
                            · exact Or.inl (fast9 113252251096080 1 4 5 2 3 11 10 6 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_10 G) (r10_6 G r6_10) (r6_7 G) (r7_1 G r1_7))
                            · rcases e1 G with r0_3|b0_3
                              · rcases e52 G with r7_8|b7_8
                                · exact Or.inl (fast9 148795652347425 0 1 7 8 9 2 10 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_8 (r8_9 G) (r9_2 G r2_9) r2_10 (r10_11 G) (r11_3 G r3_11) (r3_0 G r0_3))
                                · rcases e59 G with r9_11|b9_11
                                  · rcases e32 G with r3_8|b3_8
                                    · exact Or.inl (fast9 106068516771105 0 1 4 5 2 11 9 8 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_11 (r11_9 G r9_11) (r9_8 G) (r8_3 G r3_8) (r3_0 G r0_3))
                                    · rcases e6 G with r0_8|b0_8
                                      · exact Or.inl (fast9 123733717247265 0 1 4 5 2 3 11 9 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_0 G r0_8))
                                      · rcases e24 G with r2_8|b2_8
                                        · exact Or.inl (fast9 141244298925345 0 1 4 5 2 8 9 11 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) (r5_2 G r2_5) r2_8 (r8_9 G) r9_11 (r11_3 G r3_11) (r3_0 G r0_3))
                                        · rcases e41 G with r4_11|b4_11
                                          · rcases e40 G with r4_10|b4_10
                                            · exact Or.inl (fast9 75867115395105 0 1 7 11 10 4 5 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_5 G) (r5_2 G r2_5) (r2_3 G) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 11502770275585 0 6 7 3 2 8 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
                                          · exact Or.inr (fast10 169758623806465 0 6 3 2 8 9 5 4 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_3 G b3_6) (b3_2 G) b2_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_11 (b11_10 G) (b10_0 G b0_10))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e28 G with r3_4|b3_4
                                      · exact Or.inl (fast9 75867115525665 0 1 7 11 10 2 5 4 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_2 G r2_10) r2_5 (r5_4 G) (r4_3 G r3_4) (r3_0 G r0_3))
                                      · exact Or.inr (fast10 169905456758785 0 6 7 3 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) b3_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 169904651449345 0 6 3 2 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_3 G b3_6) (b3_2 G) b2_4 (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_0 G b0_10))
                              · rcases e57 G with r8_11|b8_11
                                · rcases e47 G with r5_11|b5_11
                                  · rcases e39 G with r4_9|b4_9
                                    · exact Or.inl (fast9 70802544736545 0 1 3 11 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                                    · rcases e17 G with r1_9|b1_9
                                      · rcases e37 G with r4_7|b4_7
                                        · exact Or.inl (fast9 106133747665185 0 1 7 4 5 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_4 G r4_7) (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                        · rcases e22 G with r2_6|b2_6
                                          · exact Or.inl (fast9 123799835116560 1 4 5 2 6 7 11 8 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_4 (r4_5 G) (r5_2 G r2_5) r2_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) (r9_1 G r1_9))
                                          · exact Or.inr (fast10 11584943825665 0 3 2 6 7 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 (b3_2 G) b2_6 (b6_7 G) (b7_4 G b4_7) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                      · rcases e34 G with r3_10|b3_10
                                        · exact Or.inl (fast9 74101079746320 1 3 10 11 8 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_1 G r1_4))
                                        · exact Or.inr (fast10 11220726157345 0 1 9 8 4 5 6 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_10 (b10_0 G b0_10))
                                  · exact Or.inr (fast10 169695039135745 0 3 7 6 9 8 4 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_7 (b7_6 G) b6_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) b5_11 (b11_10 G) (b10_0 G b0_10))
                                · exact Or.inr (fast10 169841065795585 0 3 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                        · rcases e57 G with r8_11|b8_11
                          · rcases e14 G with r1_6|b1_6
                            · rcases e41 G with r4_11|b4_11
                              · rcases e43 G with r5_7|b5_7
                                · exact Or.inl (fast9 106134283421985 0 1 4 5 7 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_7 r7_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                · rcases e46 G with r5_10|b5_10
                                  · exact Or.inl (fast9 111630499383585 0 1 4 5 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                  · rcases e17 G with r1_9|b1_9
                                    · rcases e29 G with r3_5|b3_5
                                      · exact Or.inl (fast9 106132941388065 0 1 3 5 4 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_5 (r5_4 G) r4_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                                      · rcases e3 G with r0_5|b0_5
                                        · exact Or.inl (fast9 123514679473185 0 1 3 2 9 8 11 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 (r3_2 G) r2_9 (r9_8 G) r8_11 (r11_4 G r4_11) (r4_5 G) (r5_0 G r0_5))
                                        · rcases e58 G with r9_10|b9_10
                                          · exact Or.inl (fast9 97264953461025 0 1 6 7 11 8 9 10 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_6 (r6_7 G) r7_11 (r11_8 G r8_11) (r8_9 G) r9_10 (r10_2 G r2_10) (r2_0 G r0_2))
                                          · exact Or.inr (fast10 11648796935425 0 6 7 3 2 5 4 8 9 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 (b8_9 G) b9_10 (b10_0 G b0_10))
                                    · exact Or.inr (fast10 225928644385 0 1 9 8 4 5 2 3 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_9 (b9_8 G) (b8_4 G b4_8) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) (b6_0 G b0_6))
                              · exact Or.inr (fast10 113903415927040 2 3 7 6 4 11 10 8 9 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_11 (b11_10 G) (b10_8 G b8_10) (b8_9 G) (b9_5 G b5_9) (b5_2 G b2_5))
                            · exact Or.inr (fast10 11034902943265 0 1 6 7 3 2 5 4 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 b8_10 (b10_0 G b0_10))
                          · exact Or.inr (fast10 169359996044545 0 6 7 3 2 5 4 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_5 (b5_4 G) b4_8 b8_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 186333740212480 2 3 7 6 4 5 9 8 10 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_11 G) (b11_2 G b2_11))
                · exact Or.inr (fast10 11035222688545 0 1 2 3 7 6 4 5 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 b8_10 (b10_0 G b0_10))
            · rcases e6 G with r0_8|b0_8
              · rcases e59 G with r9_11|b9_11
                · rcases e16 G with r1_8|b1_8
                  · rcases e46 G with r5_10|b5_10
                    · exact Or.inl (fast9 75904963785345 0 2 3 11 10 5 4 1 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_10 G) (r10_5 G r5_10) (r5_4 G) (r4_1 G r1_4) r1_8 (r8_0 G r0_8))
                    · rcases e4 G with r0_6|b0_6
                      · exact Or.inl (fast9 123435363624225 0 1 8 9 2 3 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_8 (r8_9 G) (r9_2 G r2_9) (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                      · rcases e2 G with r0_4|b0_4
                        · rcases e13 G with r1_5|b1_5
                          · exact Or.inl (fast9 70738120356465 0 2 3 11 9 8 1 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_9 G r9_11) (r9_8 G) (r8_1 G r1_8) r1_5 (r5_4 G) (r4_0 G r0_4))
                          · exact Or.inr (fast10 11293451913505 0 1 5 9 8 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_5 b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_0 G b0_10))
                        · exact Or.inr (fast10 11293452044545 0 4 5 9 8 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 11009985448225 0 1 8 5 4 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_8 (b8_5 G b5_8) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 169905490305280 2 3 7 6 4 5 8 9 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_8 (b8_9 G) b9_11 (b11_10 G) (b10_2 G b2_10))
              · exact Or.inr (fast10 11211848911105 0 8 9 5 4 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_8 (b8_9 G) (b9_5 G b5_9) (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_0 G b0_10))
        · rcases e57 G with r8_11|b8_11
          · rcases e21 G with r2_5|b2_5
            · rcases e39 G with r4_9|b4_9
              · exact Or.inl (fast9 70802544736545 0 1 3 11 8 9 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_8 G r8_11) (r8_9 G) (r9_4 G r4_9) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
              · rcases e26 G with r2_10|b2_10
                · rcases e49 G with r6_9|b6_9
                  · exact Or.inl (fast9 123515541948705 0 1 7 6 9 8 11 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_9 (r9_8 G) r8_11 (r11_3 G r3_11) (r3_2 G) (r2_0 G r0_2))
                  · rcases e34 G with r3_10|b3_10
                    · rcases e2 G with r0_4|b0_4
                      · exact Or.inl (fast9 70802544867105 0 1 3 11 8 9 2 5 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_11 (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) r2_5 (r5_4 G) (r4_0 G r0_4))
                      · rcases e27 G with r2_11|b2_11
                        · rcases e50 G with r6_10|b6_10
                          · exact Or.inl (fast9 111631367407905 0 1 7 6 10 11 8 9 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_6 G) r6_10 (r10_11 G) (r11_8 G r8_11) (r8_9 G) (r9_2 G r2_9) (r2_0 G r0_2))
                          · rcases e1 G with r0_3|b0_3
                            · rcases e38 G with r4_8|b4_8
                              · exact Or.inl (fast9 92384755398945 0 1 3 10 11 8 4 5 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_10 (r10_11 G) (r11_8 G r8_11) (r8_4 G r4_8) (r4_5 G) (r5_2 G r2_5) (r2_0 G r0_2))
                              · rcases e10 G with r1_2|b1_2
                                · rcases e37 G with r4_7|b4_7
                                  · exact Or.inl (fast9 131943010505505 0 1 2 5 4 7 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_5 (r5_4 G) r4_7 r7_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                  · rcases e20 G with r2_4|b2_4
                                    · rcases e44 G with r5_8|b5_8
                                      · exact Or.inl (fast9 131967170679585 0 1 2 4 5 8 11 10 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_8 r8_11 (r11_10 G) (r10_3 G r3_10) (r3_0 G r0_3))
                                      · rcases e47 G with r5_11|b5_11
                                        · rcases e30 G with r3_6|b3_6
                                          · exact Or.inl (fast9 105555135075105 0 1 2 4 5 11 7 6 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_0 G r0_3))
                                          · rcases e33 G with r3_9|b3_9
                                            · exact Or.inl (fast9 106132942394145 0 1 2 4 5 11 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 r2_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                                            · exact Or.inr (fast10 11585225715745 0 1 4 5 6 7 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                        · exact Or.inr (fast10 169832763031585 0 1 4 7 6 8 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_7 (b7_6 G) b6_8 (b8_9 G) (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
                                    · exact Or.inr (fast10 11585255068705 0 1 4 2 3 7 6 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                                · exact Or.inr (fast10 11584970113825 0 1 2 3 7 6 4 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) b4_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                            · exact Or.inr (fast10 8068503150625 0 1 4 5 9 8 10 6 7 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_6 G b6_10) (b6_7 G) (b7_3 G b3_7) (b3_0 G b0_3))
                        · exact Or.inr (fast10 169326489597985 0 1 4 5 6 7 3 2 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_11 (b11_10 G) (b10_0 G b0_10))
                    · exact Or.inr (fast10 11366752817185 0 1 4 5 9 8 6 7 3 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) b3_10 (b10_0 G b0_10))
                · exact Or.inr (fast10 11293448964385 0 1 4 9 8 6 7 3 2 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_9 (b9_8 G) (b8_6 G b6_8) (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_10 (b10_0 G b0_10))
            · exact Or.inr (fast10 11035788666145 0 1 4 5 2 3 7 6 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_10 (b10_0 G b0_10))
          · rcases e43 G with r5_7|b5_7
            · rcases e20 G with r2_4|b2_4
              · rcases e33 G with r3_9|b3_9
                · rcases e26 G with r2_10|b2_10
                  · rcases e38 G with r4_8|b4_8
                    · exact Or.inl (fast9 507616004385 0 1 7 5 4 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) r4_8 (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                    · rcases e24 G with r2_8|b2_8
                      · rcases e49 G with r6_9|b6_9
                        · exact Or.inl (fast9 276580284705 0 1 3 9 6 7 5 4 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_3 r3_9 (r9_6 G r6_9) (r6_7 G) (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) (r2_0 G r0_2))
                        · rcases e1 G with r0_3|b0_3
                          · exact Or.inl (fast9 580630451745 0 1 7 5 4 2 8 9 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 (r7_5 G r5_7) (r5_4 G) (r4_2 G r2_4) r2_8 (r8_9 G) (r9_3 G r3_9) (r3_0 G r0_3))
                          · exact Or.inr (fast10 169841065795585 0 3 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                      · exact Or.inr (fast10 11035469903905 0 1 4 5 6 7 3 2 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_8 b8_10 (b10_0 G b0_10))
                  · exact Or.inr (fast10 169841065795840 2 3 7 6 4 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2_3 G) b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_2 G b2_10))
                · exact Or.inr (fast10 11585225715745 0 1 4 5 6 7 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_5 G) b5_6 (b6_7 G) (b7_3 G b3_7) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 169360878687265 0 1 4 2 3 7 6 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 (b4_2 G b2_4) (b2_3 G) b3_7 (b7_6 G) b6_8 b8_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 169841602527265 0 1 4 6 7 5 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_5 G b5_7) b5_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
    · exact Or.inr (fast10 11584692170785 0 1 3 7 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_3 b3_7 (b7_6 G) (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
  · rcases e12 G with r1_4|b1_4
    · rcases e3 G with r0_5|b0_5
      · rcases e14 G with r1_6|b1_6
        · exact Or.inl (fast9 70370196992625 0 2 3 11 7 6 1 4 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl r0_2 (r2_3 G) r3_11 (r11_7 G r7_11) (r7_6 G) (r6_1 G r1_6) r1_4 (r4_5 G) (r5_0 G r0_5))
        · rcases e40 G with r4_10|b4_10
          · rcases e28 G with r3_4|b3_4
            · rcases e47 G with r5_11|b5_11
              · rcases e30 G with r3_6|b3_6
                · exact Or.inl (fast9 87962662701345 0 1 4 5 11 7 6 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_3 G r3_6) (r3_2 G) (r2_0 G r0_2))
                · rcases e10 G with r1_2|b1_2
                  · rcases e4 G with r0_6|b0_6
                    · exact Or.inl (fast9 123147607425825 0 1 2 3 4 5 11 7 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_2 (r2_3 G) r3_4 (r4_5 G) r5_11 (r11_7 G r7_11) (r7_6 G) (r6_0 G r0_6))
                    · rcases e57 G with r8_11|b8_11
                      · rcases e33 G with r3_9|b3_9
                        · exact Or.inl (fast9 88467740789025 0 1 4 5 11 8 9 3 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_4 (r4_5 G) r5_11 (r11_8 G r8_11) (r8_9 G) (r9_3 G r3_9) (r3_2 G) (r2_0 G r0_2))
                        · rcases e21 G with r2_5|b2_5
                          · exact Or.inl (fast9 75867117484065 0 1 7 11 10 4 3 2 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl (r0_1 G) r1_7 r7_11 (r11_10 G) (r10_4 G r4_10) (r4_3 G r3_4) (r3_2 G) r2_5 (r5_0 G r0_5))
                          · exact Or.inr (fast10 11583582664225 0 1 6 4 5 2 3 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_4 G b4_6) (b4_5 G) (b5_2 G b2_5) (b2_3 G) b3_9 (b9_8 G) b8_10 (b10_0 G b0_10))
                      · exact Or.inr (fast10 169841310848545 0 1 6 7 3 2 9 8 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_11 (b11_10 G) (b10_0 G b0_10))
                  · exact Or.inr (fast10 11583618433825 0 1 2 3 6 4 5 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_2 (b2_3 G) b3_6 (b6_4 G b4_6) (b4_5 G) b5_9 (b9_8 G) b8_10 (b10_0 G b0_10))
              · exact Or.inr (fast10 169806959498785 0 1 6 7 3 2 9 5 11 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_5 G b5_9) b5_11 (b11_10 G) (b10_0 G b0_10))
            · exact Or.inr (fast10 11583581677345 0 1 6 5 4 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_5 G b5_6) (b5_4 G) (b4_3 G b3_4) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
          · exact Or.inr (fast10 11477285688865 0 1 6 7 3 2 9 5 4 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_5 G b5_9) (b5_4 G) b4_10 (b10_0 G b0_10))
      · exact Or.inr (fast10 11584938403585 0 5 4 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b0_5 (b5_4 G) b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
    · exact Or.inr (fast10 11584936306465 0 1 4 6 7 3 2 9 8 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b0_1 G) b1_4 b4_6 (b6_7 G) (b7_3 G b3_7) (b3_2 G) b2_9 (b9_8 G) b8_10 (b10_0 G b0_10))
end WildCycles.Offset
